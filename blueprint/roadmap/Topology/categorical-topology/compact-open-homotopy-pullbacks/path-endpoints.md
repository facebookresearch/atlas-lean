# Path Endpoints

Let $B$ be a topological space, an object of `TopCat.{u}`, and write $PB$ for its compact-open [path object](path-object.md). The endpoint map $PB \to B \times B$ is the morphism into the binary product $B \times B$ in `TopCat` whose two components are the evaluations [at time $0$](path-eval-zero.md) and [at time $1$](path-eval-one.md); on points it sends $\gamma$ to $(\gamma(0), \gamma(1))$.

## Sources

- [`TopCat.pathEndpoints`](https://github.com/facebookresearch/atlas-lean/blob/0da66c1f084735bec7271ba9366a689fd3509d33/MathlibExt/Topology/Category/TopCat/HomotopyPullback.lean#L50).
