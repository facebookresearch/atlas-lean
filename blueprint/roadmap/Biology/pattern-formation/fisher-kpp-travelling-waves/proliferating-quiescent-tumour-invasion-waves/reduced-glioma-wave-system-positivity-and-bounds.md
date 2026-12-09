# Reduced glioma wave system: positivity and bounds

This page concerns the reduced travelling-wave system of the proliferating–quiescent glioma model, which Canosa's approximation produces. It asks whether solutions started from positive data keep their sign and stay bounded along the wave coordinate.

**Model.** Let $p(x,t)$ and $q(x,t)$ be the densities of proliferating and quiescent (functionally necrotic) tumour cells, normalised so that $p+q\le 1$, and let $w=1-p-q$ be the free space or available growth factor. In one space dimension the model is the cross-diffusion system

$$\partial_t p=\partial_x\!\Big[\tfrac{Dp}{p+q}\,\partial_x(p+q)\Big]+\rho\,g(w)\,p-k\,\delta(w)\,p,\qquad
\partial_t q=\partial_x\!\Big[\tfrac{Dq}{p+q}\,\partial_x(p+q)\Big]+k\,\delta(w)\,p,$$

with $D,\rho,k>0$. The birth and quiescence functions satisfy

$$g'(w)\ge0,\quad \delta'(w)\le0,\quad g(1)=1,\ \delta(1)=0,\quad g(0)=0,\ \delta(0)=1,$$

so birth grows and quiescence shrinks with available growth factor, there is only birth when $w=1$, and only quiescence when $w=0$. Rescaling $x=\sqrt{D/k}\,\hat x$, $t=\hat t/k$ leaves the single parameter $\hat\rho=\rho/k$.

**Reduced profile.** Seek waves $p(\xi)$, $q(\xi)$ with $\xi=\hat x-c\hat t$, where $c$ is the wave speed. With $z=-\xi/c$ and the terms of order $1/c^2$ dropped (Canosa's approximation), the profile satisfies

$$\frac{dp}{dz}=p\,\big(\hat\rho\,g(w)-\delta(w)\big),\qquad \frac{dw}{dz}=-p\,\hat\rho\,g(w).$$

**Lemma.** Suppose $g(w)=w\,G(w)$ with $G$ bounded, $g$ strictly increasing and $\delta$ strictly decreasing on $[0,1]$. Then, for the reduced system, solutions with positive initial data stay positive and bounded.

## Depends on

None.

## Proof depends on

None.

## Expansion

Positivity follows from writing each equation as $x'=x\,f$ with bounded $f$; boundedness from $d(p+w)/dz=-\delta(w)\le0$.

## Sources

- L. Han, S. Eikenberry, C. He, L. Johnson, M. C. Preul, E. J. Kostelich, Y. Kuang, "Patient-specific parameter estimates of glioblastoma multiforme growth dynamics from a model with explicit birth and death rates", *Mathematical Biosciences and Engineering* (2019), Appendix, Lemma 1, <https://doi.org/10.3934/mbe.2019265>, PMCID PMC7304543.
