# Continuous Hilbert traces and the energy identity

Let $V\hookrightarrow H\hookrightarrow V^*$ be a real Gelfand triple and $T>0$. Every $u\in L^2(0,T;V)$ with distributional time derivative $u'\in L^2(0,T;V^*)$ has a unique representative in $C([0,T];H)$. For this representative and $0\le s\le t\le T$,

$$\|u(t)\|_H^2-\|u(s)\|_H^2=2\int_s^t\langle u'(r),u(r)\rangle_{V^*,V}\,dr.$$

## Proof sketch

For a smooth $w$, choose a time $s$ at which $\|w(s)\|_H^2$ is no larger than its time average. If $c$ is the norm of the embedding $V\hookrightarrow H$, the smooth energy identity and Cauchy–Schwarz give

$$\sup_t\|w(t)\|_H^2\le (c^2/T)\|w\|_{L^2(V)}^2+2\|w'\|_{L^2(V^*)}\|w\|_{L^2(V)}.$$

Apply this to differences of smooth-time approximants to obtain uniform convergence in $H$. Their dual products converge in $L^1$, so the integrated identity passes to every $s,t$. The same limit gives the weak derivative of $(u(t),v)_H$ for fixed $v\in V$. Uniqueness follows from continuity and equality almost everywhere.

## Depends on

- [A real Gelfand Hilbert triple](gelfand-hilbert-triple.md)

## Proof depends on

- [Smooth approximation in the Hilbert-triple energy space](smooth-time-density.md)

## Sources

- John K. Hunter, [Notes on Partial Differential Equations](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), §6.B, Theorem 6.41, printed pp. 208–209, especially (6.45)–(6.46) and the integrated identity in the proof on p. 209.
