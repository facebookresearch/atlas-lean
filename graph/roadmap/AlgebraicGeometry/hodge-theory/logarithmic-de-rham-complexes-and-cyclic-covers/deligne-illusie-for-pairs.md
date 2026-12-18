# Deligne–Illusie theorem for pairs lifting to the Witt vectors of length two

This node is still to be broken down. Let $p$ be a prime, $S$ a scheme over $\mathbb{F}_p$ with a
lifting $\tilde S$ to $\mathbb{Z}/p^2$ (a scheme flat over $\mathbb{Z}/p^2$ whose reduction modulo $p$
is $S$), and $f \colon X \to S$ a smooth proper morphism of relative dimension at most $p$. Let $D
\subset X$ be a divisor with normal crossings over $S$, written as $D = A + B$ with $A$ and $B$ reduced
and without common components, and put

$$\Omega^\bullet_{X/S}(A, B) = \Omega^\bullet_{X/S}(\log (A + B))(-A).$$

Write $X'$ and $D'$ for the base changes of $X$ and $D$ along the absolute Frobenius of $S$, and
suppose that the pair $D' \subset X'$ extends to a pair $\tilde D' \subset \tilde X'$ over $\tilde S$.
Then:

1. every sheaf $E_1^{ab} = R^b f_* \Omega^a_{X/S}(A, B)$ is locally free, and its formation commutes
   with any base change;
2. the Hodge to de Rham spectral sequence $E_1^{ab} \Longrightarrow \mathbb{R}^{a+b} f_*
   \Omega^\bullet_{X/S}(A, B)$ degenerates at $E_1$.

Esnault and Viehweg present this as a generalization of their Theorem 8.3, the theorem of Deligne and
Illusie, whose degeneration statement is the case $D = 0$ over a perfect field $k$ of characteristic
$p \ge \dim X$ with $\tilde S = \operatorname{Spec} W_2(k)$: the Hodge to de Rham spectral sequence of
a proper smooth variety over such a field that lifts to $W_2(k)$ degenerates at $E_1$.

They prove it in Lectures 9 and 10, from the Cartier isomorphism (Theorem 9.14 and Corollary 9.17),
the splitting of the truncated de Rham complex induced by the lifting (Theorem 10.16, Corollary 10.17
and Proposition 10.19), duality for the Frobenius (Lemmas 9.19 and 9.20) and cohomology and base
change. The [Deligne–Illusie](../../not-yet-classified/deligne-illusie.md) page states the
decomposition of the de Rham complex over $\mathbb{F}_p$ for $D = 0$ in relative dimension less than
$p$. A good expansion has pages for these steps.

## Depends on

- [Logarithmic differential forms along a normal crossing divisor](logarithmic-differential-forms.md),
  for the logarithmic forms along $A + B$

## Proof depends on

- [Integrable logarithmic connections and their residues](integrable-logarithmic-connections.md),
  for the residues of $d$ on $\mathcal{O}_X(-A)$, used in the Cartier isomorphism for
  $\Omega^\bullet_{X/S}(A, B)$
- [Residue conditions and quasi-isomorphisms of logarithmic de Rham complexes](residue-conditions-and-quasi-isomorphisms.md),
  for the quasi-isomorphism replacing the twist by $-pA$ with the twist by $-A$

## Sources

- H. Esnault and E. Viehweg, *Lectures on Vanishing Theorems*, DMV Seminar 20, Birkhäuser, 1992;
  electronic version on H. Esnault's page, <https://page.mi.fu-berlin.de/esnault/books/esvibuch.pdf>
  (page numbers of the electronic version): Theorem 8.3, p. 83; Theorem 9.14, p. 101; Notation 9.16
  and Corollary 9.17, p. 103; Lemmas 9.19 and 9.20, p. 104; Theorem 10.16, p. 115; Corollary 10.17,
  Remark 10.18, Proposition 10.19 and Remark 10.20, pp. 116–121; Theorem 10.21 with its proof,
  pp. 121–123.
