# Singular arcs of extremals of the self-replicator allocation problem

Along an extremal of the self-replicator's growth-maximization problem, allocation to the gene-expression machinery is full where the switching function is positive and zero where it is negative. An abnormal extremal has no singular arc, and on a singular arc of a normal extremal the state is the growth-optimal steady state with the growth-optimal allocation.

**Setting.** Use the [self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md) with constants $E_M>0$ and $K>0$. Let $\alpha$ be an admissible control and $(p,r):[0,\infty)\to\Omega$ an absolutely continuous solution of the model with control $\alpha$. With

$$
H(p,r,\lambda_p,\lambda_r,\lambda_0,\alpha)=\lambda_pE_M(1-r)-r\,\frac{p}{K+p}\bigl[\lambda_p(1+p)+\lambda_rr+\lambda_0\bigr]+\alpha\,\lambda_r\,r\,\frac{p}{K+p},
$$

the control and trajectory form an **extremal** with multipliers $\lambda_0\le0$ and $\lambda=(\lambda_p,\lambda_r):[0,\infty)\to\mathbb R^2$ absolutely continuous, with $(\lambda(t),\lambda_0)\ne(0,0)$ for every $t$, if for almost every $t$

$$
\dot\lambda_p=r\,\frac{K}{(K+p)^2}\bigl[\lambda_p(1+p)+\lambda_r(r-\alpha)+\lambda_0\bigr]+r\,\frac{p}{K+p}\,\lambda_p,\qquad
\dot\lambda_r=\lambda_pE_M+\frac{p}{K+p}\bigl[\lambda_p(1+p)+\lambda_r(2r-\alpha)+\lambda_0\bigr],
$$

$\alpha(t)$ maximizes $v\mapsto H(p(t),r(t),\lambda(t),\lambda_0,v)$ over $v\in[0,1]$, and $H(p(t),r(t),\lambda(t),\lambda_0,\alpha(t))$ takes one constant value. The extremal is **normal** if $\lambda_0<0$ and **abnormal** if $\lambda_0=0$. Its **switching function** is $\varphi=\lambda_r\,r\,p/(K+p)$, and a **singular arc** is an interval of positive length on which $\varphi$ vanishes identically.

**Statement.** For an extremal:

1. $\alpha(t)=1$ for almost every $t$ with $\varphi(t)>0$, and $\alpha(t)=0$ for almost every $t$ with $\varphi(t)<0$;
2. if the extremal is abnormal, it has no singular arc;
3. if the extremal is normal, then on every singular arc $p=\sqrt{E_MK}$, $r=\alpha^*_{\mathrm{opt}}=\dfrac{E_M+\sqrt{KE_M}}{E_M+2\sqrt{KE_M}+1}$, and $\alpha=\alpha^*_{\mathrm{opt}}$ almost everywhere.

The source identifies the point of part 3 with its optimal steady state, the state attaining the optimal growth rate. It applies these properties to an overtaking-optimal control, for which the infinite-horizon maximum principle that it cites supplies such multipliers; that application, the order of singular arc $q=2$ with the Kelley condition, which the source states without the computation, entry into a singular arc by chattering, and the conjectured global structure of optimal trajectories are not part of this page.

## Depends on

- [Self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md)

## Proof depends on

- [Self-replicator model of dynamic resource allocation](self-replicator-model-of-dynamic-resource-allocation.md)

## Expansion

*Proof, following the source.* (1) $H$ is affine in $\alpha$ with coefficient $\varphi$, so the maximization condition forces $\alpha=1$ where $\varphi>0$ and $\alpha=0$ where $\varphi<0$. On a singular arc $I$, $r>0$ and $p>0$ give $\lambda_r\equiv0$ on $I$, hence $\dot\lambda_r=0$ almost everywhere on $I$, and the adjoint equation for $\lambda_r$ gives, almost everywhere on $I$, the relation $(\ast)$

$$
\lambda_pE_M+\frac{p}{K+p}\bigl[\lambda_p(1+p)+\lambda_0\bigr]=0.
$$

(2) If $\lambda_0=0$, $(\ast)$ reads $\lambda_p\bigl(E_M+p(1+p)/(K+p)\bigr)=0$, so $\lambda_p=0$ on $I$ and $(\lambda,\lambda_0)=(0,0)$ there, which is excluded. (3) If $\lambda_0<0$, $(\ast)$ gives $H=\lambda_pE_M(1-r)+r\lambda_pE_M=\lambda_pE_M$ almost everywhere on $I$, so $\lambda_p$ is constant on $I$. The adjoint equation for $\lambda_p$, with $\lambda_r=0$, $\dot\lambda_p=0$ and $r>0$, gives $K[\lambda_p(1+p)+\lambda_0]+p(K+p)\lambda_p=0$, and with $(\ast)$ this becomes $\lambda_p(K+p)(p^2-E_MK)/p=0$. If $\lambda_p=0$, $(\ast)$ forces $\lambda_0=0$; so $p^2=E_MK$ on $I$. Then $dp/dt=0$ gives $(1-r)E_M=(1+p)\,p\,r/(K+p)$, whose solution with $K=p^2/E_M$ is the stated value of $r$, and $dr/dt=0$ with $p,r>0$ gives $\alpha=r$.

*Hypotheses.* The source states the maximum principle with $(\lambda,\lambda_0)\ne0$; the page requires $(\lambda(t),\lambda_0)\ne(0,0)$ at every $t$. The constancy of $H$ along an extremal is stated by the source for this autonomous system and is part of the definition of an extremal here.

## Sources

- N. Giordano, F. Mairet, J.-L. Gouzé, J. Geiselmann and H. de Jong, *Dynamical allocation of cellular resources as an optimal control problem: novel insights into microbial growth strategies*, PLOS Computational Biology 12 (2016) e1004802, <https://doi.org/10.1371/journal.pcbi.1004802>, published version: Supporting Information S3 Text ("Solution of optimal control problem", published supplementary PDF), Section S3.2 (Hamiltonian, adjoint equations (S3.3)–(S3.4), maximization condition (S3.5), normal and abnormal extremals, switching function, constancy of the Hamiltonian) and Section S3.3 (singular arcs: abnormal case; normal case, $\lambda_p$ constant, $p=\sqrt{E_MK}$, $r=r^*_{\mathrm{opt}}$, $\alpha=\alpha^*_{\mathrm{opt}}$); main text, Methods, Eq. (22) ($\alpha^*_{\mathrm{opt}}$).
