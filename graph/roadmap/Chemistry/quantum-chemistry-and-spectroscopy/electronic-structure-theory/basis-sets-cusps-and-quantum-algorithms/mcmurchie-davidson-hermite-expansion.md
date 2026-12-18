# McMurchie-Davidson Hermite Expansion

A product of two Cartesian Gaussians is a finite combination of Hermite Gaussians at the product center with coefficients $E^{ij}_t$ given by three-term recurrences, and Coulomb integrals over Hermite Gaussians reduce to Boys-function integrals $R_{tuv}$ with their own recurrences.

One dimension. For exponents $a,b>0$ and centers $A,B\in\mathbb{R}$ put $p=a+b$, $P=(aA+bB)/p$, $\mu=ab/p$, $X_{AB}=A-B$, $X_{PA}=P-A$, $X_{PB}=P-B$, and let $\Lambda_t(x)=\partial_P^{\,t}\,e^{-p(x-P)^2}$ be the Hermite Gaussians. For integers $i,j\ge0$,

$$
(x-A)^i(x-B)^j e^{-a(x-A)^2}e^{-b(x-B)^2}=\sum_{t=0}^{i+j}E^{ij}_t\,\Lambda_t(x),
$$

where $E^{00}_0=e^{-\mu X_{AB}^2}$, $E^{ij}_t=0$ for $t<0$ or $t>i+j$, and

$$
E^{i+1,j}_t=\frac{1}{2p}E^{ij}_{t-1}+X_{PA}E^{ij}_t+(t+1)E^{ij}_{t+1},\qquad E^{i,j+1}_t=\frac{1}{2p}E^{ij}_{t-1}+X_{PB}E^{ij}_t+(t+1)E^{ij}_{t+1}.
$$

Three dimensions. A product of Cartesian Gaussians on centers $A,B\in\mathbb{R}^3$ factorizes over $x,y,z$, so it equals $\sum_{t,u,v}E^{ij}_tE^{kl}_uE^{mn}_v\Lambda_{tuv}$ with $\Lambda_{tuv}(r)=\partial_{P_x}^t\partial_{P_y}^u\partial_{P_z}^ve^{-p|r-P|^2}$. For a point $C\in\mathbb{R}^3$ let $F_n(T)=\int_0^1s^{2n}e^{-Ts^2}\,ds$ be the Boys function and define $R^n_{000}=(-2p)^nF_n(p|P-C|^2)$ and

$$
R^n_{t+1,u,v}=t\,R^{n+1}_{t-1,u,v}+X_{PC}R^{n+1}_{tuv},
$$

with analogous recurrences in $u$ and $v$ (using $Y_{PC}$, $Z_{PC}$), terms with a negative index being zero, and $R_{tuv}=R^0_{tuv}$. Then

$$
\int_{\mathbb{R}^3}\frac{\Lambda_{tuv}(r)}{|r-C|}\,dr=\frac{2\pi}{p}R_{tuv},
$$

so the nuclear-attraction integral of the product above equals $\frac{2\pi}{p}\sum_{t,u,v}E^{ij}_tE^{kl}_uE^{mn}_vR_{tuv}$, a finite exact expression.

## Context

This expansion is one of the standard exact schemes for evaluating molecular integrals over Gaussian basis functions. It reduces all Coulomb-type integrals to finitely many Boys-function evaluations and algebraic recurrences.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Gaussian product theorem gives $e^{-a(x-A)^2}e^{-b(x-B)^2}=e^{-\mu X_{AB}^2}e^{-p(x-P)^2}$. Writing $x-A=(x-P)+X_{PA}$ and using the Hermite relation $(x-P)\Lambda_t=\frac{1}{2p}\Lambda_{t+1}+t\Lambda_{t-1}$, which follows from the Hermite polynomial three-term recurrence, gives the $E$ recurrences by induction on $i+j$. For the Coulomb part, differentiation in $P$ commutes with integration in $r$, and $\int e^{-p|r-P|^2}|r-C|^{-1}dr=\frac{2\pi}{p}F_0(p|P-C|^2)$; the recurrence for $R^n$ follows from $\frac{d}{dT}F_n=-F_{n+1}$ and the chain rule. Prerequisites are the Gaussian product theorem, Hermite polynomial recurrences, the Boys-function representation of the Gaussian Coulomb integral via $|r|^{-1}=\frac{2}{\sqrt\pi}\int_0^\infty e^{-s^2|r|^2}ds$, and differentiation under the integral sign.

## Sources

- L. E. McMurchie and E. R. Davidson, One- and two-electron integrals over Cartesian Gaussian functions, J. Comput. Phys. 26 (1978) 218-231. [doi:10.1016/0021-9991(78)90092-X](https://doi.org/10.1016/0021-9991%2878%2990092-X)
