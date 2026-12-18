# Weidelt–Parker D+ theorem for the one-dimensional magnetotelluric inverse problem

The one-dimensional magnetotelluric response is a Stieltjes function of frequency that determines the conductivity profile uniquely. Finitely many response values can be fitted by some profile exactly when they can be fitted by a stack of thin conducting sheets, and the best possible fit is always attained by such a stack.

Let depth be $z\ge0$ and let $\mu_0>0$ be the magnetic permeability. An admissible conductivity profile is a pair $(L,\sigma)$, where $L\in(0,\infty]$ and $\sigma$ is a positive Borel measure on $[0,L)$, finite on each $[0,z]$ with $z<L$, and not identically zero when $L=\infty$. When $L<\infty$ the profile is terminated at depth $L$ by a perfect conductor. For angular frequency $\omega>0$ (time dependence $e^{i\omega t}$), the horizontal electric field $E$ solves the quasi-static induction equation

$$E''(z)=i\omega\mu_0\,\sigma\,E(z)\quad\text{on}\quad(0,L),$$

in the distributional sense, with $E$ bounded on $[0,L)$, $E(L)=0$ if $L<\infty$, and $E(0)\ne0$. The response, with units of length, is $c(\omega)=-E(0)/E'(0)$.

1. (Weidelt representation) For every admissible profile there are a number $a\ge0$ and a positive Borel measure $\tau$ on $[0,\infty)$ with $\int(1+\lambda)^{-1}d\tau(\lambda)<\infty$ such that

    $$c(\omega)=a+\int_{[0,\infty)}\frac{d\tau(\lambda)}{\lambda+i\omega}\quad\text{for all}\quad\omega>0,$$

    where $a=\lim_{\omega\to\infty}c(\omega)$ is the thickness of the insulating top layer.

2. (Uniqueness) Conversely, every function of this form that is not identically zero is the response of exactly one admissible profile. Hence the complete response $\{c(\omega):\omega>0\}$ determines $(L,\sigma)$ uniquely.

3. (The class $D^+$) A profile is in $D^+$ if $\sigma=\sum_{n=1}^{K}\tau_n\delta_{z_n}$ with $0\le z_1<\dots<z_K$ and conductances $\tau_n>0$, either over an insulating half-space ($L=\infty$) or over a perfect conductor at some depth $L>z_K$. The responses of $D^+$ profiles are exactly the functions in item 1 with $\tau$ a finite sum of point masses. The number of point masses equals the number of sheets, and the profile has an insulating base exactly when $\tau$ has an atom at $\lambda=0$.

4. (Parker's existence theorem) Let $0<\omega_1<\dots<\omega_M$ and let $c_1,\dots,c_M\in\mathbb{C}$ be data. An admissible profile with $c(\omega_j)=c_j$ for all $j$ exists if and only if a $D^+$ profile with at most $2M$ sheets does. This happens if and only if there are $a\ge0$ and a positive measure $\tau$ with $c_j=a+\int d\tau(\lambda)/(\lambda+i\omega_j)$, a convex feasibility problem.

5. (Best fit lies in $D^+$) For standard errors $s_j>0$, the misfit

    $$\chi^2=\sum_{j=1}^{M}\frac{|c(\omega_j)-c_j|^2}{s_j^2}$$

    attains its infimum over all admissible profiles. The minimizing response vector $(c(\omega_1),\dots,c(\omega_M))$ is unique, and it is realized by a $D^+$ profile with at most $2M$ sheets.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Weidelt, The inverse problem of geomagnetic induction, *Zeitschrift für Geophysik* 38 (1972), pp. 257–289, credited for items 1 and 2, as presented in R. L. Parker, *Geophysical Inverse Theory*, Princeton University Press (1994), [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), Chapter 5, §5.06, pp. 333–344 (not read; unverified).
- R. L. Parker, The inverse problem of electromagnetic induction: existence and construction of solutions based on incomplete data, *Journal of Geophysical Research* 85(B8) (1980), pp. 4421–4428, [DOI:10.1029/jb085ib08p04421](https://doi.org/10.1029/jb085ib08p04421), credited for item 3 and the $2M$-sheet bounds in items 4 and 5, as presented in R. L. Parker, *Geophysical Inverse Theory*, Princeton University Press (1994), [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), Chapter 5, §5.06, pp. 333–344, and §5.08, pp. 351–367 (not read; unverified).
- R. L. Parker and K. A. Whaler, Numerical methods for establishing solutions to the inverse problem of electromagnetic induction, *Journal of Geophysical Research* 86(B10) (1981), pp. 9574–9584, [DOI:10.1029/jb086ib10p09574](https://doi.org/10.1029/jb086ib10p09574), credited for the $D^+$ best-fit construction in item 5, as presented in R. L. Parker, *Geophysical Inverse Theory*, Princeton University Press (1994), [DOI:10.1515/9780691206837](https://doi.org/10.1515/9780691206837), Chapter 5, §5.08, pp. 351–367 (not read; unverified).
