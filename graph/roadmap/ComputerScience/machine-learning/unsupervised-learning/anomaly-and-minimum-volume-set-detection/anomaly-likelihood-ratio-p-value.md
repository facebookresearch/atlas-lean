# Likelihood-ratio p-value for anomaly detection

Let $P_0$ have density $f_0$ on $[0,1]^d$, with $d\ge 1$, and let $f_1$ be a known
$P_0$-measurable mixing density on the same cube, both with respect to Lebesgue
measure. Write $r(x)=f_1(x)/f_0(x)$
where $f_0(x)>0$, and $r(x)=+\infty$ where $f_0(x)=0<f_1(x)$. Assume there is
no open ball in the cube on which $f_0>0$ and $r$ is constant and nonzero.

For a test point $\eta$ in the cube where $r$ is defined, the **multivariate p-value**
is the nominal mass of the upper tail, including ties:

$$
p(\eta)=P_0\{x:f_0(x)>0,\ r(x)\ge r(\eta)\}.
$$

In the singular case $f_0(\eta)=0<f_1(\eta)$ the assigned value is $0$.
The definition assigns no value at a common zero of the two densities.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Zhao and V. Saligrama, [*Anomaly Detection with Score functions based on Nearest Neighbor Graphs*](https://proceedings.neurips.cc/paper_files/paper/2009/file/996a7fa078cc36c46d02f9af3bef918b-Paper.pdf), Advances in Neural Information Processing Systems 22 (2009), §3, Definition 1 and the paragraph following it, p. 4.
