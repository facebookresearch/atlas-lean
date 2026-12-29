# A sufficient uniform decay regime in Perron’s example

If $\alpha>1/\sqrt2$, the zero solution of Perron’s full system is asymptotically stable: sufficiently small initial data at a positive starting time stay small and tend to zero. This is a sufficient condition, not a classification of all values of $\alpha$.

Here the bound $|h(t)-h(s)|\le\sqrt2\,|t-s|$ controls the linear propagator for **all** $t\ge s>0$: its diagonal entries are bounded by $e^{-\alpha(t-s)}$ and $e^{-(2\alpha-\sqrt2)(t-s)}$, respectively.

## Depends on

- [Perron’s triangular system](perrons-triangular-system.md)

## Proof depends on

- [Exponential decay under a locally linearly bounded nonlinear perturbation](../../../contractive-solutions/exponential-decay-under-a-locally-linearly-bounded-nonlinearity.md): Teschl's Theorem 3.26, which also gives global forward existence. Apply it to the system shifted to start at a positive time $t_0$: that page assumes $A$ continuous on $[0,\infty)$, and Perron's coefficient $\sin(\log t)+\cos(\log t)$ has no limit as $t\downarrow0$.
- [Linear propagator and decay from a fixed time](linear-propagator-and-decay-from-a-fixed-time.md)
- [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): the derivative of $h$ is the sum of the sine and cosine of $\log t$, bounded in absolute value by $\sqrt2$.
- [Variation of constants for time-varying linear systems](../../../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [Gronwall inequality in integral form](../../../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)

## Expansion

Attach the local estimate $|u|^2\le\delta\|(u,v)\|$ for the quadratic term, and apply Theorem 3.26, (3.166)–(3.168), p. 101, with the uniform propagator bound from the Perron example on p. 102. For the variation-of-constants and Grönwall argument Teschl refers back to the proof of Theorem 3.20, p. 98.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=113), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §3.7, p. 102, first paragraph of the Perron example continuation, using the sufficient estimate in Theorem 3.26, p. 101, (3.165)–(3.168).
