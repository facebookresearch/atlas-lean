# The exponential on its time-one domain

Let $p$ be a point of a finite-dimensional Hausdorff, second-countable smooth Riemannian manifold without boundary. Write $\gamma_v:J_v\to M$ for its maximal Levi–Civita geodesic starting at $p$ with velocity $v\in T_pM$. Its time-one endpoint defines a smooth map

$$E_p:D_p\longrightarrow M,\qquad D_p=\{v:1\in J_v\},\qquad E_p(v)=\gamma_v(1).$$

The domain is an open neighbourhood of zero, star-shaped about zero, and $E_p(0)=p$. For **every** $v\in T_pM$ and $s\in\mathbb R$ one has $sv\in D_p$ if and only if $s\in J_v$; in that case $E_p(sv)=\gamma_v(s)$. No value outside $D_p$ is specified.

## Proof

The constant curve at $p$ is the geodesic with initial velocity zero, on all of $\mathbb R$. For $s\ne0$, changing the clock of $\gamma_v$ by $t\mapsto st$ multiplies velocity by $s$ and covariant acceleration by $s^2$. The reparametrised curve therefore solves the initial-value problem for $sv$ on $\{t:st\in J_v\}$. Maximality gives inclusion in $J_{sv}$ and agreement there on the smaller domain. Applying the same argument with $1/s$ to the second geodesic gives the reverse inclusion. Evaluation at $t=1$ proves both claims about $sv$; the constant curve handles $s=0$. The segment from zero to $v\in D_p$ stays in $D_p$ because $J_v$ is an interval containing zero and one. Openness has a different reason: $v\mapsto (1,(p,v))$ pulls the open flow domain back to $D_p$. Composing this map with the smooth evolution there and projecting to $M$ proves smoothness.

For example, in the flat open interval $(-1,2)$ the shot from zero is $t\mapsto tv$ as long as $-1<tv<2$. Its time-one domain is $(-1,2)$, not even symmetric about zero.

## Depends on

- [Maximal geodesics and smooth dependence on initial data](../../geodesic-flow/maximal-geodesic-from-initial-data.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Definition 16.5, the rescaling argument and Definition 16.6 (pp. 445–447).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011 author manuscript, §2.4.3, equation (2.41), Lemma 2.36 and Corollary 2.37 (pp. 105–106); the domain equivalence for arbitrary initial velocity follows by inverse rescaling.
- [Tau Ceti, Hopf–Rinow roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/HopfRinow/README.md#layer-1-the-geodesic-equation-the-flow-and-the-exponential-map), layer 1.
