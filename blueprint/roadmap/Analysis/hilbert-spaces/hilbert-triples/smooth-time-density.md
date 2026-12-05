# Smooth approximation in the Hilbert-triple energy space

Let $V\hookrightarrow H\hookrightarrow V^*$ be a real Gelfand triple and $T>0$. If $u\in L^2(0,T;V)$ has distributional time derivative $u'\in L^2(0,T;V^*)$, then there are $u_n\in C^1([0,T];V)$ with $u_n\to u$ in $L^2(0,T;V)$ and $u_n'\to u'$ in $L^2(0,T;V^*)$.

## Proof sketch

Split $u$ by smooth cutoffs near the two endpoints, reflect each piece across its endpoint, and extend by zero away from the interval. Since $u,u'\in L^2(0,T;V^*)$, the extension agrees from both sides in $V^*$ at each reflection point, so its weak derivative is given by the reflected derivatives and cutoff terms, without endpoint masses. Mollify the resulting compactly supported function in time. Its mollifications are smooth with values in $V$; their weak derivatives in $V^*$ are the mollifications of the extended derivative. The Bochner $L^2$ approximate-identity property gives both limits on restriction to $[0,T]$.

## Depends on

- [A real Gelfand Hilbert triple](gelfand-hilbert-triple.md)

## Sources

- John K. Hunter, [Notes on Partial Differential Equations](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf), §6.B, proof of Theorem 6.41, printed p. 208, endpoint reflection and the two simultaneous $L^2$ convergence assertions preceding (6.48).
