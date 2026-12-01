# The m-primary Shafarevich–Tate and Selmer groups do not depend on S

Let $K$, $A$, $S$, $G_S$ and $m$ be as in
[The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md): $S$ contains the
archimedean places and the places of bad reduction of $A$, and $m \ge 1$ is a unit in $R_{K,S}$. Then inflation along
$G_K \to G_S$ gives isomorphisms

$$\text{Ш}_S(K, A)(m) \xrightarrow{\ \sim\ } \text{Ш}(K, A)(m), \qquad S_S(K, A, m) \xrightarrow{\ \sim\ } S(K, A, m),$$

and, at finite level, isomorphisms $\text{Ш}_S(K, A)[m] \cong \text{Ш}(K, A)[m]$ and $S_S(K, A)_m \cong S^{(m)}(K, A)$.

Proof. The first two are Milne's corollary of the inflation sequences, which he proves through the kernel–cokernel
sequence of $H^1(K, A)(m) \to \bigoplus_{\text{all } v} H^1(K_v, A)(m) \to \bigoplus_{v \notin S} H^1(K_v, A)(m)$: by the inflation
sequences, the classes of $H^1(K, A)(m)$ with trivial localization outside $S$ are the image of $H^1(G_S, A)(m)$, on which
inflation is injective, so the classes with trivial localization at every place are the image of $\text{Ш}_S(K, A)(m)$; the
same argument with $H^1(K, A(m))$ in place of $H^1(K, A)(m)$ gives the second. Taking the elements killed by
$m$ in the first gives $\text{Ш}_S(K, A)[m] \cong \text{Ш}(K, A)[m]$. Inflation maps the Selmer sequence for $S$ to the one for
the set of all places, with the identity on $A(K)/mA(K)$ and this isomorphism on the third terms, so the five lemma makes
$S_S(K, A)_m \to S^{(m)}(K, A)$ an isomorphism.

## Depends on

- [The Shafarevich–Tate and Selmer groups of an abelian variety](selmer-and-shafarevich-tate-groups.md)
- [Inflation, restriction and conjugation](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/inflation-restriction-and-conjugation.md), for inflation

## Proof depends on

- [The inflation sequences for restricted ramification](inflation-sequences-for-restricted-ramification.md)
- [The Selmer exact sequence](selmer-exact-sequence.md), for $S$ and for the set of all places, for the finite-level Selmer groups

## Sources

- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, Corollary 6.6, pp. 76–77 ("The groups $\text{Ш}_S(K, A)(m)$ and $S_S(K, A, m)$ are independent of $S$ (provided $S$
  satisfies the conditions at the start of this section)"; for $S$ the set of all primes they are $\text{Ш}(K, A)(m)$ and
  $S(K, A, m)$), and Proposition 6.4, p. 75, for the finite-level comparison through the five lemma.
