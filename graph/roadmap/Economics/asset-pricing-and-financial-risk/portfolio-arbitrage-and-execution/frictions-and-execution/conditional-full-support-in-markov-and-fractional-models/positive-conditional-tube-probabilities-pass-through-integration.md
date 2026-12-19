# Positive conditional tube probabilities pass through integration

**Lemma (Guasoni, Rásonyi and Schachermayer, Section 4.3, proof of Lemma 4.5 after (30)).** Let $X$ be a real continuous process adapted to a filtration $(\mathcal F_s)_{0\le s\le T}$ and set $Y_s=\int_0^s X_u\,du$. Fix $0\le t<T$ and $\eta>0$. Let $f$ be an $\mathcal F_t$-measurable random path with values in $C^1([t,T])$ such that $f(t)=Y_t$ almost surely. Write $\|h\|_\infty=\sup_{t\le s\le T}|h(s)|$ for the uniform norm on $[t,T]$. Then

$$
\mathbb P\!\left(\|Y|_{[t,T]}-f\|_\infty<\eta\mid\mathcal F_t\right)>0
$$

almost surely on the event where

$$
\mathbb P\!\left(\|X|_{[t,T]}-f'\|_\infty<\frac{\eta}{T-t}\mid\mathcal F_t\right)>0.
$$

## Proof

On paths where $f(t)=Y_t$, for each $s\in[t,T]$ one has $Y_s-f(s)=\int_t^s (X_u-f'(u))\,du$. Thus

$$
\|Y|_{[t,T]}-f\|_\infty\le (T-t)\|X|_{[t,T]}-f'\|_\infty.
$$

Up to a null set, the tube around $f'$ for $X$ is therefore contained in the tube around $f$ for $Y$. Conditioning on $\mathcal F_t$ preserves the comparison of their probabilities.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.3, proof of Lemma 4.5, integration step after (30), pp. 514–515.
