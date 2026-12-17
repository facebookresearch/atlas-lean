# Local hyperbolic contact diffeomorphisms

Fix an integer $d\ge 1$ and a real number $\ell>1$. Write $y=(y_0,y^+,y^-)$ for the Euclidean coordinates on $\mathbb R^{2d+1}$, where $y^+,y^-\in\mathbb R^d$. Define the standard contact form and two cones by

$$
\alpha_0=dy_0+\sum_{j=1}^d(y_j^+\,dy_j^- - y_j^-\,dy_j^+),\qquad C_+=\{v:\|v^-\|\le \|v^+\|/10\},\qquad C_-=\{v:\|v^+\|\le \|v^-\|/10\}.
$$

Here $v=(v_0,v^+,v^-)$, all norms are Euclidean, and $\pi_\perp(v)=(0,v^+,v^-)$. A smooth diffeomorphism $F:U\to U'$ between open subsets of the Euclidean open unit ball is $\ell$-hyperbolic contact if $F^*\alpha_0=\alpha_0$ and the following hold for each $y\in U$. With $A=DF_y$ and tangent spaces identified by the Euclidean coordinates, require

$$
A(\mathbb R^{2d+1}\setminus C_-)\subset C_+,\qquad A^{-1}(\mathbb R^{2d+1}\setminus C_+)\subset C_-.
$$

Also require $\|A\pi_\perp v\|\ge\ell\|\pi_\perp v\|$ for every $v\notin C_-$ and $\|A^{-1}\pi_\perp v\|\ge\ell\|\pi_\perp v\|$ for every $v\notin C_+$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Tsujii, "Contact Anosov flows and the Fourier–Bros–Iagolnitzer transform", Ergodic Theory Dynam. Systems 32 (2012), 2083–2118, doi:10.1017/S0143385711000605, arXiv:1010.0396v3, Definition 3.1 and equation (1).
