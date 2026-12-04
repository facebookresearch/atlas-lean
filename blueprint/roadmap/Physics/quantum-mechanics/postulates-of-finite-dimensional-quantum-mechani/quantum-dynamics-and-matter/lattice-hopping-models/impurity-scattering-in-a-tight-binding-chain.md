# Reflection and transmission at an impurity in a tight-binding chain

A plane wave of wave number $k$ inside the band, incident on the impurity of a tight-binding chain, is reflected with amplitude $-F/(F-2iA\sin kb)$ and transmitted with amplitude one plus that, and the reflection and transmission probabilities add up to one.

**Theorem.** Let $E_0\in\mathbb R$, $A>0$, $F\in\mathbb R$, $b>0$ and $H_F$ the [tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md). Let $0<kb<\pi$ and $E=E_0-2A\cos kb$. For $\alpha_0,\beta,\gamma\in\mathbb C$ let $a$ be the sequence

$$
a_n=e^{iknb}+\beta e^{-iknb}\ \ (n<0),\qquad a_0=\alpha_0,\qquad a_n=\gamma e^{iknb}\ \ (n>0).
$$

Then $H_Fa=Ea$ if and only if

$$
\beta=\frac{-F}{F-2iA\sin kb},\qquad \gamma=1+\beta=\frac{-2iA\sin kb}{F-2iA\sin kb},\qquad\alpha_0=\gamma .
$$

In that case $|\beta|^2+|\gamma|^2=1$, and the reflection probability is $|\beta|^2=F^2/(F^2+4A^2\sin^2kb)$.

The denominators do not vanish because $\sin kb>0$. The reflection probability is $0$ only for $F=0$, tends to $1$ at the band edges $kb\to0$ and $kb\to\pi$ when $F\ne0$, and tends to $1$ as $|F|\to\infty$. The identity $|\beta|^2+|\gamma|^2=1$ expresses conservation of the probability current, since the incident, reflected and transmitted waves have the same group velocity in absolute value. Continued to complex $k$, the reflection amplitude has a pole at $F=2iA\sin kb$, which for $kb=i\kappa b$ with $\kappa>0$ and $F<0$ gives the energy of the [bound state at the impurity](impurity-bound-state-in-a-tight-binding-chain.md), as Feynman observes.

## Depends on

- [Tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md)

## Proof depends on

- [Tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md)

## Expansion

For $|n|\ge2$ the equation $(H_Fa)_n=Ea_n$ holds for each of the two plane waves because $E=E_0-A(e^{ikb}+e^{-ikb})$. The equation at $n=-1$ holds if and only if $a_0$ equals the left formula continued to $n=0$, that is $\alpha_0=1+\beta$, and the one at $n=1$ if and only if $\alpha_0=\gamma$. With these, the equation at $n=0$ reads $(E-E_0-F)\gamma=-A(\gamma e^{ikb}+e^{-ikb}+\beta e^{ikb})$; substituting $\beta=\gamma-1$ and $E-E_0=-2A\cos kb$ gives $\gamma(F-2iA\sin kb)=-2iA\sin kb$. Then $|\beta|^2+|\gamma|^2=(F^2+4A^2\sin^2kb)/|F-2iA\sin kb|^2=1$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Sections 13-6 and 13-8 ([official online edition](https://www.feynmanlectures.caltech.edu/III_13.html#Ch13-S6)); the source obtains the reflected amplitude in its Eq. (13.37), the relation $\gamma=1+\beta$, and the conservation identity, and relates the bound state to a pole of the scattering amplitude.
