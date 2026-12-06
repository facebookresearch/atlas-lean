# Cofibrations and homotopy extension

An inclusion $A\hookrightarrow X$ has the homotopy extension property
if, for every space $Y$, every continuous map $f:X\to Y$, and every homotopy
$h:A\times I\to Y$ with $h(a,0)=f(a)$, there is a continuous map
$H:X\times I\to Y$ with $H(x,0)=f(x)$ and $H|_{A\times I}=h$.
Such an inclusion is a cofibration. The data $f,h$ agree on the intersection of $X\times\{0\}$ and
$A\times I$. If $A$ is closed, the gluing lemma makes the resulting
function on their union continuous. The extension property asks for a
continuous map on all of $X\times I$.

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Chapter 0, Homotopy Extension Property, p. 14.
- ATLAS, Set.HasHomotopyExtensionProperty at baseline 0eacee4269d7ef118d45f0bce817555d7def6114 — [source edition](https://github.com/facebookresearch/atlas-lean/blob/0eacee4269d7ef118d45f0bce817555d7def6114/MathlibExt/Topology/Homotopy/Cofibration.lean), definition Set.HasHomotopyExtensionProperty, beginning at line 34.
