# Single-species chemostat with unit yield

Let $D>0$ be the removal rate and $S_{\rm in}>0$ the input substrate concentration. Let $\mu:[0,\infty)\to\mathbb R$ be a specific growth rate satisfying $\mu\in C^1([0,\infty))$, $\mu(0)=0$, and $\mu$ strictly increasing ($s<s'$ implies $\mu(s)<\mu(s')$).

Specializing the [chemostat vector field](vector-field.md) to unit yield $y=1$ (with feed concentration $S_{\rm in}$), the single-species chemostat with unit yield is the system

$$
\dot s=D(S_{\rm in}-s)-\mu(s)x,\qquad
\dot x=(\mu(s)-D)x.
$$

Here $t\ge0$ is time, $s(t)\ge0$ is the substrate concentration, $x(t)\ge0$ is the species density, and dots denote derivatives with respect to time.

## Depends on

- [The chemostat vector field](vector-field.md)

## Proof depends on

None.

## Related results

- [Forward invariance and global existence for the chemostat](chemostat-invariance-and-global-existence.md)

## Sources

- A. Rapaport and M. Veruete, *A new proof of the competitive exclusion principle in the chemostat*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 3755–3764, <https://doi.org/10.3934/dcdsb.2018314>; open version: arXiv:1711.06928v2, <https://arxiv.org/abs/1711.06928v2>. Section 2, system (1) with $N=1$, Assumption 1 (which writes “increasing”), and Definition 1 (which specifies “the unique solution” of $\mu_i(s)=D$, corroborating the strict reading).
