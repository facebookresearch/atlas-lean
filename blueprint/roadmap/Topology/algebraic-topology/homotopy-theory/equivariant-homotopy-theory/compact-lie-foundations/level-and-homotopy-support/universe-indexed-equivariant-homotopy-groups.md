# Universe-indexed equivariant homotopy groups

Fix a G-universe $U$ with a chosen trivial orthogonal copy of $\mathbb R^\infty$ and a classical G-prespectrum $X$ on $U$. For closed $H\le G$ and $q\ge0$, define $\pi_q^H(X;U)=\operatorname{colim}_{V\subset U}\pi_q((\Omega^V X(V))^H)$. For $r>0$, define $\pi_{-r}^H(X;U)=\operatorname{colim}_{V\supset\mathbb R^r}\pi_0((\Omega^{V-\mathbb R^r}X(V))^H)$. Here $V$ is finite-dimensional and G-invariant, $\mathbb R^r$ is the chosen trivial subspace, and $\Omega^L Y=F_*(S^L,Y)$. These are stabilized abelian groups.

## Construction

Transition maps are induced by the adjoint prespectrum structure and $S^V\wedge S^{W-V}\cong S^W$. To construct the abelian group structure in every degree, choose $k\ge0$ with $q+k\ge2$ and work cofinally with $V\supset\mathbb R^k$. Splitting off the trivial directions and commuting their loops with H-fixed points identifies the formula with the filtered colimit of abelian groups $\pi_{q+k}((\Omega^{V-\mathbb R^k}X(V))^H)$. Addition is computed after passing two representatives to a common larger indexing subspace. For negative $q=-r$, take $k\ge r+2$, so the required containment is literal, not just a dimension inequality. For an orthogonal G-spectrum apply the construction to its underlying U-prespectrum. No universe-change isomorphism is claimed. Concretely, representatives from two indexing stages become equal when their images agree at a common larger G-subspace; addition and inverses are computed there. This supplies the directed colimit without assuming a spectrum model structure or a loop-recognition theorem.

## Depends on

- [A classical universe-indexed G-prespectrum](../point-set-universe-models/classical-universe-g-prespectrum.md)
- [A representation universe for a compact Lie group](../point-set-universe-models/representation-g-universe.md)
- [Finite indexing representations and cofinal collections](../point-set-universe-models/universe-indexing-representations.md)
- [The conjugation action on a function space](../point-set-universe-models/conjugation-function-g-space.md)
- [The sphere G-diagram](../point-set-universe-models/orthogonal-sphere-g-diagram.md)
- [Homotopy groups of a based space](../../../higher-homotopy-groups/homotopy-group.md)
- [Abelian group](../../../../../../GroupTheory/group-basics/abelian-group.md)
- [The classical prespectrum underlying an orthogonal G-spectrum](../point-set-universe-models/underlying-classical-g-prespectrum.md)

## Sources

- M. A. Mandell and J. P. May, Equivariant orthogonal spectra and S-modules, Memoirs of the AMS159,no755(2002) — [checked source](https://www.math.uchicago.edu/~may/BOOKS/MM.pdf), III Definition3.2 pp40–41; following paragraph records abelian groups.
- A. Hatcher, Algebraic Topology, Cambridge University Press(2002) — [checked source](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §4.1 pp339–343, ordinary homotopy groups, loop concatenation and commutativity.
