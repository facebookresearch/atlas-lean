# The adding map in an integer base is uniquely ergodic with an explicit eigenbasis

Write $e(x) = \exp(2\pi i x)$. Let $b \ge 2$ be an integer, let $X = \{0, \dots, b-1\}^{\mathbb N}$ with the product topology, and let $T : X \to X$ add $1$ to the first digit with carry to the right, so that $(b-1, b-1, \dots)$ is sent to $(0, 0, \dots)$. For $x \in X$ and $n \ge 0$ let $N_n(x) = \sum_{i < n} x_i b^i$. Then:

1. the uniform product measure $\mu$ is the only $T$-invariant Borel probability measure on $X$;
2. for $r \in \mathbb Z[1/b]/\mathbb Z$, written as $r = m/b^n$, the function $\varphi_r(x) = e\bigl(m N_n(x)/b^n\bigr)$ depends only on $r$, and $\varphi_r \circ T = e(r)\, \varphi_r$;
3. the functions $\varphi_r$, $r \in \mathbb Z[1/b]/\mathbb Z$, form an orthonormal basis of $L^2(\mu)$.

For $b = 2$ this is the [dyadic adding map](../../../../NumberTheory/digits-numeration/digit-properties/binary-digit-sums-and-the-trollope-delange-formu/dyadic-odometer.md), and its eigenvalues are the roots of unity whose order is a power of two. For a prime $b = p$ the digits identify $X$ with the $p$-adic integers $\mathbb Z_p$, and $T$ is $x \mapsto x + 1$.

## Depends on

- [The dyadic adding map](../../../../NumberTheory/digits-numeration/digit-properties/binary-digit-sums-and-the-trollope-delange-formu/dyadic-odometer.md) (the case $b = 2$)

## Proof depends on

- [Measurable cylinders form a π-system](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-cylinders-form-a-pi-system.md)
- [Fourier inversion on a finite abelian group](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)
- [Stone–Weierstrass density for a separating algebra](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)

## Expansion

A good expansion links:

- a page for the adding map $T$ in base $b$ on $\{0, \dots, b-1\}^{\mathbb N}$, its continuity, and the relation $N_n(Tx) \equiv N_n(x) + 1 \pmod{b^n}$;
- a page for item 1: an invariant probability measure gives every cylinder of length $n$ the mass $b^{-n}$, so it is the uniform product measure, which is invariant;
- a page for item 2: the function $\varphi_r$ does not depend on the fraction $m/b^n$ that represents $r$, and it is an eigenfunction with eigenvalue $e(r)$;
- a page for item 3: the functions $\varphi_r$ with $b^n r = 0$ are an orthonormal basis of the functions of the first $n$ digits, and the functions of finitely many digits are dense in $L^2(\mu)$.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.12, p. 65 (not read; unverified), for addition with carry in an integer base; E.58(1–3), pp. 169–170 and 182–184 (not read; unverified), for the spectrum in the case $b = 2$; E.69(3), pp. 200 and 206 (not read; unverified), for the $p$-adic integers.

The main result, for every integer base $b \ge 2$, is derived here.
