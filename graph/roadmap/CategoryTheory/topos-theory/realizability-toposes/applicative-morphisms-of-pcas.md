# The category of PCAs and applicative morphisms

Use partial combinatory algebras (PCAs) in the weak sense: application is a partial binary operation, written by juxtaposition and associated to the left. There are elements $k,s$ such that, for all $a,b,c$ in the carrier, $sab$ is defined, $kab$ is defined and equals $a$, and whenever $ac(bc)$ is defined, $sabc$ is defined and equals it.

An arrow from a PCA $A$ to a PCA $B$ is a relation $\gamma\subseteq A\times B$ with nonempty fibers $\gamma(a)=\{b\in B:(a,b)\in\gamma\}$ and a uniform tracking witness: there is one $r\in B$ such that whenever $aa'$ is defined in $A$, every $b\in\gamma(a)$ and $b'\in\gamma(a')$ give a defined value $rbb'$ in $\gamma(aa')$. The witness is not part of the arrow. Composition is relational composition, and the identity on each carrier is its diagonal relation.

## Depends on

- [Assemblies, modest sets and partitioned assemblies](assemblies-over-a-partial-combinatory-algebra.md)

## Proof depends on

None.

## Sources

- E. Faber and J. van Oosten, "Effective operations of type 2 in PCAs", Computability 5(2) (2016), 127–146, doi:10.3233/COM-150048; arXiv:1408.4984v1, Definitions 2.1 and 2.3, pp. 2–3, and Definition 2.6 and the following paragraph, p. 5.
