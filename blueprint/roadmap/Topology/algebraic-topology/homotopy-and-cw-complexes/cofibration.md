# Cofibrations and homotopy extension

An inclusion $A\hookrightarrow X$ has the homotopy extension property
if, for every space $Y$, every map $f:X\to Y$, and every homotopy
$h:A\times I\to Y$ with $h(a,0)=f(a)$, there is a map
$H:X\times I\to Y$ with $H(x,0)=f(x)$ and $H|_{A\times I}=h$.
Such an inclusion is a cofibration. The data $f,h$ agree on the intersection of $X\times\{0\}$ and
$A\times I$. If $A$ is closed, the gluing lemma makes the resulting
function on their union continuous. The extension property asks for a
continuous map on all of $X\times I$.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Chapter 0, “The Homotopy Extension Property”.
