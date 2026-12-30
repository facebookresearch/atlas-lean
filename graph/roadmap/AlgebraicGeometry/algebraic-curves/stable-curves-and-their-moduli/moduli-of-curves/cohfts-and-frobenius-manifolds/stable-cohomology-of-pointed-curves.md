# Looijenga's stable cohomology formula for smooth pointed curves

Let $g\ge 2$ and $n\ge 0$. Write $f:\mathcal M_{g,n}\to\mathcal M_g$ for the map forgetting the $n$ ordered marks on a smooth complex curve of genus $g$. Let $\psi_i$ be the first Chern class of the cotangent line at mark $i$.

Give each variable $x_i$ degree two. The graded ring map

$$
H^*(\mathcal M_g;\mathbb Q)[x_1,\ldots,x_n]
\longrightarrow H^*(\mathcal M_{g,n};\mathbb Q),\qquad
c\longmapsto f^*c,\quad x_i\longmapsto\psi_i
$$

is an isomorphism in each total degree $k$ with $0\le k<(g-1)/2$. For $n=0$ the map is the identity.

## Depends on

- [Smooth pointed curves and their compactification](../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Forgetting a mark](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Cotangent line classes](../tautological-ring/psi-classes-on-mbar-gn.md)

## Proof depends on

- [Homological stability for surfaces with framed marks](homological-stability-for-framed-marks.md)

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), [arXiv:0712.0160v3](https://arxiv.org/abs/0712.0160v3), §2.15 and Corollary 2.18 (Looijenga), pp. 15–16.
