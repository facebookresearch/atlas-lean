# Cofibrations and homotopy extension

An inclusion $A\hookrightarrow X$ has the homotopy extension property
if, for every space $Y$, every map $f:X\to Y$, and every homotopy
$h:A\times I\to Y$ with $h(a,0)=f(a)$, there is a map
$H:X\times I\to Y$ with $H(x,0)=f(x)$ and $H|_{A\times I}=h$.
Such an inclusion is a cofibration. The data $f,h$ specify one map on
$X\times\{0\}\cup A\times I$; the property asks that this map extend.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Chapter 0, “The Homotopy Extension Property”.
