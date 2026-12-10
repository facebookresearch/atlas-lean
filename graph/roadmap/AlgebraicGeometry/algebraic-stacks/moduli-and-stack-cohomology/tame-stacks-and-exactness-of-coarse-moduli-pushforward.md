# Tame algebraic stacks and exactness of coarse moduli pushforward

A locally finitely presented Artin stack $\mathcal{X}$ over $S$ with finite inertia is tame—meaning $\pi_* \colon \mathrm{QCoh}(\mathcal{X}) \to \mathrm{QCoh}(M)$ is exact—if and only if every geometric stabilizer group scheme is linearly reductive, in which case formation of $M$ commutes with arbitrary base change.

Let $S$ be a scheme, let $\mathcal{X}$ be an algebraic stack locally of finite presentation over $S$ with finite inertia $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ (in particular $\Delta_{\mathcal{X}}$ is quasi-compact and separated under the standing conventions of Abramovich–Olsson–Vistoli), and let $\pi \colon \mathcal{X} \to M$ be its Keel–Mori coarse moduli space. Say $\mathcal{X}$ is **tame** if the pushforward functor $\pi_* \colon \mathrm{QCoh}(\mathcal{X}) \to \mathrm{QCoh}(M)$ is exact.

**Theorem (Abramovich–Olsson–Vistoli).** The following conditions on $\mathcal{X}$ are equivalent:

1. $\mathcal{X}$ is tame ($\pi_* \colon \mathrm{QCoh}(\mathcal{X}) \to \mathrm{QCoh}(M)$ is exact);
2. for every algebraically closed field $k$ and every object $\xi \in \mathcal{X}(\mathrm{Spec}(k))$, the finite stabilizer group scheme $\mathrm{Aut}_{\mathcal{X}}(\xi) \to \mathrm{Spec}(k)$ is **linearly reductive** (every finite-dimensional algebraic representation over $k$ is semisimple, equivalently an extension of a finite constant group of order invertible in $k$ by a finite diagonalizable group scheme);
3. there exists an étale covering $M' \to M$ such that $\mathcal{X} \times_M M'$ is equivalent to a quotient stack $[U/G]$ where $U \to M'$ is finite and $G$ is a finite linearly reductive group scheme over $M'$.

When these equivalent conditions hold, for every morphism of algebraic spaces $M' \to M$ (not necessarily flat), the base change $\mathcal{X} \times_M M' \to M'$ is the coarse moduli space of $\mathcal{X} \times_M M'$. In particular, $B\mu_n = [\mathrm{Spec}(k)/\mu_n]$ is a tame algebraic stack over $k$ in **every** characteristic (since $\mu_n$ is diagonalizable, hence linearly reductive even when $\mathrm{char}(k) \mid n$), with coarse moduli space $B\mu_n \to \mathrm{Spec}(k)$.

## Depends on

- [Keel–Mori theorem on coarse moduli spaces](keel-mori-coarse-moduli-space-theorem.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Classifying stack Bμₙ: diagonal, inertia, and the Deligne–Mumford versus Artin dichotomy](../artin-and-deligne-mumford-stacks/classifying-stack-b-mu-n.md)

## Proof depends on

- [Keel–Mori theorem on coarse moduli spaces](keel-mori-coarse-moduli-space-theorem.md)
- [Permanence properties of Keel–Mori coarse moduli spaces](properties-of-keel-mori-coarse-moduli-spaces.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Classifying stack Bμₙ: diagonal, inertia, and the Deligne–Mumford versus Artin dichotomy](../artin-and-deligne-mumford-stacks/classifying-stack-b-mu-n.md)

## Sources

- D. Abramovich, M. Olsson, and A. Vistoli, [*Tame stacks in positive characteristic*](https://doi.org/10.5802/aif.2378), Ann. Inst. Fourier 58 (2008), no. 4, Theorem 2.19, Theorem 3.2, and Corollary 3.3, pp. 1057–1091.
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §11.3.
