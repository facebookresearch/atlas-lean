# Vialov–Nye–Halfar Exact Shallow-Ice Sheet Profiles

The isothermal shallow-ice equation on a flat bed admits an explicit self-similar spreading solution without accumulation. Vialov (1958) states that it also admits an explicit steady profile under uniform accumulation, and Nye (1952) states that a perfectly plastic ice sheet has a parabolic profile.

Let $H(x,t)\geq0$ be the ice thickness over a flat bed, with $x\in\mathbb{R}^d$ and $d\in\{1,2\}$. Let $\rho$ be the ice density, $g$ gravity, $A>0$ the Glen rate factor and $n\geq1$ the flow exponent. The shallow-ice equation with accumulation $M$ is

$$\partial_t H=\nabla\cdot\left(\Gamma H^{n+2}|\nabla H|^{n-1}\nabla H\right)+M,\qquad \Gamma=\frac{2A(\rho g)^n}{n+2}.$$

The theorem has three parts.

1. **Vialov steady profile.** Let $d=1$, let $M>0$ be constant and let $L>0$. Vialov (1958) states that the function

    $$H(x)=\left(\frac{2^nM}{\Gamma}\right)^{\frac{1}{2n+2}}L^{1/2}\left(1-\left(\frac{|x|}{L}\right)^{\frac{n+1}{n}}\right)^{\frac{n}{2n+2}},\qquad |x|\leq{L},$$

    is the unique even function that is continuous on $[-L,L]$, $C^1$ on $(-L,L)$, satisfies $H(\pm{L})=0$ and has steady flux equal to the accumulation integrated from the divide:

    $$-\Gamma H^{n+2}|H'|^{n-1}H'=Mx,\qquad |x|<L.$$

2. **Nye plastic profile.** Nye (1952) states that, if ice is perfectly plastic with yield stress $\tau_0>0$, so that $\rho gH|H'|=\tau_0$ on $0<|x|<L$ with $H(\pm{L})=0$, then

    $$H(x)=\sqrt{\frac{2\tau_0(L-|x|)}{\rho g}}.$$

3. **Halfar similarity solution.** Let $M=0$, let $H_0,R_0>0$, and set $\beta=\frac{1}{(2n+1)d+n+1}$, $\alpha=d\beta$ and

    $$t_0=\frac{\beta}{\Gamma}\left(\frac{2n+1}{n+1}\right)^n\frac{R_0^{n+1}}{H_0^{2n+1}}.$$

    Then the function

    $$H(x,t)=H_0\left(\frac{t_0}{t}\right)^{\alpha}\left[1-\left(\left(\frac{t_0}{t}\right)^{\beta}\frac{|x|}{R_0}\right)^{\frac{n+1}{n}}\right]_+^{\frac{n}{2n+1}},\qquad t>0,$$

    is a weak solution on $\mathbb{R}^d\times(0,\infty)$. It conserves the volume $\int H\,dx$, has margin radius $R(t)=R_0(t/t_0)^{\beta}$, has zero flux at the margin, and satisfies $H(0,t_0)=H_0$. For $d=2$ and $n=3$ the exponents are $\alpha=1/9$ and $\beta=1/18$.

## Depends on

- [Surface balance and total glacier mass change](../glaciology/glacier-mass-budget.md)

## Proof depends on

- [Surface balance and total glacier mass change](../glaciology/glacier-mass-budget.md)

## Sources

- S. S. Vialov, Regularities of glacial shields movement and the theory of plastic viscous flow, *International Association of Scientific Hydrology Publication* 47 (Symposium of Chamonix, Physics of the Movement of the Ice) (1958), pp. 266-275, at the derivation of the steady profile of an ice sheet under uniform accumulation with a power flow law, for item 1 (not read; unverified).
- J. F. Nye, A method of calculating the thicknesses of the ice-sheets, *Nature* 169 (1952), no. 4300, pp. 529-530, [DOI:10.1038/169529a0](https://doi.org/10.1038/169529a0), at the parabolic profile of a perfectly plastic ice sheet with yield stress $\tau_0$ on a flat bed, for item 2 (not read; unverified).
- P. Halfar, On the dynamics of the ice sheets, *Journal of Geophysical Research: Oceans* 86 (1981), no. C11, pp. 11065-11072, [DOI:10.1029/jc086ic11p11065](https://doi.org/10.1029/jc086ic11p11065), at the similarity solution of the plane ($d=1$) shallow-ice equation without accumulation, for item 3 with $d=1$ (not read; unverified).
- P. Halfar, On the dynamics of the ice sheets 2, *Journal of Geophysical Research: Oceans* 88 (1983), no. C10, pp. 6043-6051, [DOI:10.1029/jc088ic10p06043](https://doi.org/10.1029/jc088ic10p06043), at the similarity solution of the radially symmetric ($d=2$) shallow-ice equation without accumulation, for item 3 with $d=2$ (not read; unverified).
- E. Bueler, C. S. Lingle, J. A. Kallen-Brown, D. N. Covey and L. N. Bowman, Exact solutions and verification of numerical models for isothermal ice sheets, *Journal of Glaciology* 51 (2005), no. 173, pp. 291-306, [DOI:10.3189/172756505781829449](https://doi.org/10.3189/172756505781829449), equation (2), p. 292, the isothermal shallow-ice equation with $\Gamma=2A(\rho g)^n/(n+2)$, equation (9), p. 293, the time $t_0$, and test B, p. 298, the Halfar similarity solution with exponents $\alpha=1/9$, $\beta=1/18$ for $n=3$, for the preamble and item 3.
- R. Greve and H. Blatter, *Dynamics of Ice Sheets and Glaciers*, Springer (2009), [DOI:10.1007/978-3-642-03415-2](https://doi.org/10.1007/978-3-642-03415-2), Chapter 5, Large-Scale Dynamics of Ice Sheets, pp. 61-109, for the shallow-ice equation in the preamble (not read; unverified).
