# Topological modules and vector spaces

## Mathematical overview

A topological module over a topological ring has continuous addition and scalar multiplication. It is a **topological vector space** when the scalars form a topological field. The real and complex cases are the starting point for the locally convex theory below. A topology on a vector space need not come from a norm, and completeness is a separate condition. This guide also links to general topological module constructions; the vector-space examples do not assume that all modules have a field of scalars.

### Topological Vector Spaces

Start with continuity of addition and scalar multiplication, and with the neighborhoods of zero. Translation carries those neighborhoods to neighborhoods of any other vector. Subspaces carry the subspace topology, products carry the product topology, and quotients carry the quotient topology. For a Hausdorff space, quotienting by a closed subspace keeps the quotient Hausdorff. See the existing [closed submodule](closed-linear-subspace.md) and [finite-dimensional completeness](complete-of-finite-dimensional.md) articles; the latter specifies hypotheses on the field and on the uniform structure.

For an example, give $\mathbb R^{\mathbb N}$ the product topology. The vectors $e_n$ with a single $1$ in coordinate $n$ converge coordinatewise to zero, since each fixed coordinate is eventually zero. These vectors also lie in the space of bounded sequences, but do not converge to zero in its supremum norm. The example separates continuity and convergence in a product topology from uniform control of all coordinates.

### Continuous linear maps

A continuous linear map is a linear map that is continuous for the given topologies; continuity at zero suffices by translation. Do not require a norm bound unless the source and target have suitable norms. The [continuous dual](dual-space.md) consists of continuous linear functionals into the scalar field. The operator norm discussed there pertains to the normed setting, not to every topological vector space.

### Local convexity

For the real or complex theory, a locally convex topology has a neighborhood basis at zero made up of convex sets. Families of seminorms give a way to describe such topologies: a basic neighborhood bounds finitely many of the seminorms at once. Even when the full family separates points, an individual seminorm can vanish on nonzero vectors. Continue to [Locally convex spaces](../../Analysis/banach-spaces/duality-and-weak-topologies/locally-convex-spaces/README.md) for seminorms and completion.

### Weak and weak-star topologies

Given a topological vector space $E$ with continuous dual $E'$, the weak topology $\sigma(E,E')$ is the coarsest topology on $E$ making every functional in $E'$ continuous. The [weak-star topology](weak-star-topology.md) $\sigma(E',E)$ is instead on $E'$ and is the topology of pointwise convergence on $E$. Keep those two spaces distinct before comparing [weak convergence](../../Analysis/banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/README.md) with norm convergence or reading [Banach–Alaoglu](../../Analysis/banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/README.md). For the general scalar-ring setting, return to [Topological Rings](../topological-rings-fields/README.md).

### Sources

François Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapters 4–8 for constructions, continuity, completion, and seminorms, and Chapters 19 and 35 for the weak dual and weak topologies. H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, second edition, Springer, 1999, Chapters I–II for the basic theory and local convexity.

## Contents

- [Finite-dimensional subspaces are complete](complete-of-finite-dimensional.md)
- [Closed submodule of a module equipped with a topology](closed-linear-subspace.md)
- [Weak-star topology on the continuous dual](weak-star-topology.md)
- [Continuous dual of a topological module](dual-space.md)
- [Homology quotients of topological module complexes](homology-quotients-of-topological-module-complex/README.md)
- [Zero objects among topological modules](is-zero-of-subsingleton.md)
