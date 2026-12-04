# Enveloping algebras from groups

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

An **enveloping KL algebra** of a group means an associative unital KL
$R$-algebra $A$ with a monic group morphism $G\to A^\times$, not the
universal enveloping algebra of $T_eG$.

For $G=GL(n,R)$, $A=M_n(R)$ is such an envelope and $T_eG$ identifies with
$M_n(R)$ with commutator bracket. For $G=SL(n,R)$ the same envelope works,
and $T_eG$ identifies with trace-zero matrices; this is not generally an
associative subalgebra.

For a group $G$, the module $A=\operatorname{Lin}_R(R^G,R)$ has convolution
$$
(P*Q)(f)=P\bigl(g\mapsto Q(h\mapsto f(gh))\bigr),\qquad 1_A=\delta_e.
$$
Dirac evaluation obeys $\delta_g*\delta_h=\delta_{gh}$. If this KL module's
Dirac map is monic, it is an enveloping KL algebra. Monicity is an extra
hypothesis, not inferred from the weak SDG axioms.
For a manifold $M$, precomposition by $f^{-1}$ gives a representation of
$\operatorname{Aut}(M)$ in $\operatorname{End}_R(R^M)$ with ordinary
composition, again requiring a monic function-separation map for an envelope.

For a locally trivial finite-free bundle $E$, $\operatorname{End}(E)$ is a
KL algebra bundle enveloping $GL(E)$. Invertible linear transport induces
conjugation transport on this algebra bundle.

## Depends on

- [The Lie algebra of a microlinear group](../groups-and-their-lie-algebras/lie-algebra-of-a-group.md)
- [Neighbours of zero in an associative algebra](../groups-and-their-lie-algebras/neighbours-of-zero-in-an-algebra.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Proof depends on


## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §6.10, Examples 6.10.1–6.10.5 and the explicit injectivity cautions.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
