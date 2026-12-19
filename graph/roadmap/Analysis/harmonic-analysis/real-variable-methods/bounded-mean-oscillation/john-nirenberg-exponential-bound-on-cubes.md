# John–Nirenberg exponential bound on cubes

**John–Nirenberg exponential estimate on cubes.** For each $n\ge 1$ there are constants $c_1,c_2>0$, depending only on $n$, with the following property. Let $f$ be a real function in $\mathrm{BMO}(\mathbb R^n)$ with cube mean-oscillation seminorm $b=[f]_{\mathrm{BMO}}>0$. For every coordinate cube $Q$ of positive finite side length, let $|Q|$ be its Lebesgue measure and $f_Q=|Q|^{-1}\int_Q f(y)\,dy$ its mean. For every $0<\gamma<c_2/b$,

$$
\frac{1}{|Q|}\int_Q \exp\!\left(\gamma|f(y)-f_Q|\right)\,dy
\le 1+\frac{c_1\gamma b}{c_2-\gamma b}.
$$

## Depends on

- [Bounded mean oscillation on cubes](bounded-mean-oscillation-on-cubes.md)

## Proof depends on

- The arbitrary-dimensional John–Nirenberg tail inequality on cubes: for $t>0$, the fraction of $Q$ on which $|f-f_Q|>t$ is at most $c_1 e^{-c_2t/b}$. The general BMO estimate above is deduced here by integrating this bound against $\gamma e^{\gamma t}\,dt$ and adding one. The integral is $c_1\gamma b/(c_2-\gamma b)$ for $\gamma<c_2/b$. The interval result below alone does not supply the higher-dimensional tail bound.

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§3.2, Remark 3.16(3), p. 73](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=76), the use of the estimate for critical Sobolev functions, not a proof for arbitrary BMO inputs.

## Related topics

- [John–Nirenberg inequality](exists-volume-abs-sub-average-gt-le.md): the distribution bound for mean oscillation on intervals.
