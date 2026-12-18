# Gray-Hancock resistive-force theorem for flagellar propulsion

In resistive-force theory a slender filament with normal and tangential drag coefficients $C_N,C_T$ carrying a small-amplitude travelling wave swims with signed velocity $-(C_N/C_T-1)(kb)^2c/2$ to leading order, so it swims against the wave exactly when $C_N>C_T$.

Let a slender inextensible filament in a viscous fluid at zero Reynolds number obey the local drag law $\mathbf{f}=-(C_N\mathbf{u}_N+C_T\mathbf{u}_T)$ with constants $C_N,C_T>0$, where $\mathbf{u}_N,\mathbf{u}_T$ are the normal and tangential parts of its local velocity relative to the fluid. Let the filament be infinitely long and carry the planar wave $y(x,t)=b\sin(k(x-ct))$ with $b\ge0$, $k>0$, $c>0$, travelling in the $+x$ direction, and let it be force-free over each wavelength. Let $V$ be its signed swimming velocity along $+x$.

**Theorem (Gray and Hancock, 1955).** Under the hypotheses above

$$
V=-\Bigl(\frac{C_N}{C_T}-1\Bigr)\frac{(kb)^2}{2}\,c+O\bigl((kb)^4\bigr)\quad\text{as }kb\to0 .
$$

Thus for small $kb>0$ the filament swims opposite to the wave if $C_N>C_T$ and with it if $C_N<C_T$, while the leading term vanishes if $C_N=C_T$; slender filaments have $C_N/C_T\to2$, giving $V\approx-(kb)^2c/2$.

## Depends on

None.

## Proof depends on

- [Riemann sums on the torus](../../../MeasureTheory/integration/integrals-of-periodic-functions/tendsto-riemann-sum.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Local resistive-force law for a slender filament with constant normal and tangential coefficients
2. Force balance over one wavelength for an infinite filament carrying a travelling sinusoidal wave
3. Small-slope expansion of the averaged balance giving the signed swimming velocity and the role of drag anisotropy

## Sources

- [J. Gray and G. J. Hancock, *The propulsion of sea-urchin spermatozoa*, J. Exp. Biol. 32 (1955), 802-814](https://doi.org/10.1242/jeb.32.4.802)
