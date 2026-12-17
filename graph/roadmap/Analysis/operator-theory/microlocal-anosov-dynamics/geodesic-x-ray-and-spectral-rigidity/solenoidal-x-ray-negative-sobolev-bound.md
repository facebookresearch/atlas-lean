# Negative Sobolev estimate for solenoidal two-tensors

Let $g_0$ be a smooth metric with Anosov geodesic flow on a nonempty closed connected smooth manifold $M$ of dimension at least two. Assume its geodesic X-ray transform is solenoidally injective on symmetric two-tensors: a smooth divergence-free two-tensor whose integrals vanish on all closed geodesics is zero. Write $S=S_{g_0}M$ for the unit tangent bundle, $\mu$ for its Liouville probability measure, and $\Pi$ for Guillarmou's finite-part resolvent operator on $S$ that annihilates constants. Write $\pi_2^*h(x,v)=h_x(v,v)$ for the tensor lift, extended to distributions. For each $s>0$ there is $K>0$ such that every symmetric two-tensor $h\in H^{-s}(M;S^2T^*M)$ with $D^*h=0$ distributionally satisfies

$$
\|h\|_{H^{-s-1}(M)}\le K\left(\|\Pi\pi_2^*h\|_{H^{-s}(S)}+|\langle\pi_2^*h,1\rangle|\right).
$$

Here $D^*h=-\operatorname{Tr}_{g_0}(\nabla^{g_0}h)$ contracts the derivative index with one tensor index. The Sobolev spaces are $L^2$-based, using $g_0$ on $M$ and its Sasaki metric on $S$. The operator $\Pi\pi_2^*$ is taken by its bounded extension on solenoidal tensors, and the pairing with $1$ is the distributional extension of integration against $\mu$.

## Depends on

- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Tensorial geodesic X-ray transform and solenoidal injectivity](geodesic-x-ray-transform-and-s-injectivity.md)
- [Guillarmou's microlocal X-ray normal operator on Anosov manifolds](guillarmou-x-ray-normal-operator-on-anosov-manifolds.md)

## Proof depends on

- [Guillarmou's microlocal X-ray normal operator on Anosov manifolds](guillarmou-x-ray-normal-operator-on-anosov-manifolds.md)

## Sources

- C. Guillarmou and T. Lefeuvre, The marked length spectrum of Anosov manifolds, Ann. of Math. (2) 190 (2019), 321–344, doi:10.4007/annals.2019.190.1.6; arXiv:1806.04218v2, Lemma 3.3 specialized to rank two, with Proposition 3.2.
