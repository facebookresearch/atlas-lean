# Stephenson central-core medullary concentration ratio

In Stephenson's idealized zero-diffusion central-core countercurrent model, whole-medulla volume and solute conservation determine the papillary-to-cortical osmolality ratio in closed form from the fractional ascending-limb solute transport and the fractional urinary volume outflow.

**Theorem (Stephenson central-core concentration ratio).** Consider a steady solution of the idealized water-equilibrated [loop of Henle countercurrent multiplier model](loop-of-henle-countercurrent-multiplier.md) on $[0, L]$ with $c_1(x) = c_3(x) = c_4(x) = c(x) > 0$, cortical osmolality $c_0 = c(0) > 0$, papillary tip osmolality $c_L = c(L) > 0$, water-impermeable ascending limb ($F_{2v}(x) = -F_2 < 0$ constant), and total net medullary volume uptake leaving the cortex via the central core $F_{4v}(0) \le 0$ at osmolality $c_4(0) = c_0$. Put $F_{\mathrm{net}} := F_{1v}(0) + F_{3v}(0) + F_{4v}(0)$, and assume $F_{\mathrm{net}} > 0$ and $F_{3v}(L) \ge 0$. Define:

- the fractional urinary outflow $f_U := F_{3v}(L) / F_{\mathrm{net}} \in [0, 1)$, so $F_2 / F_{\mathrm{net}} = 1 - f_U > 0$;
- the fractional ascending-limb solute transport $f_T := T_s / (F_2 c_L) \in [0, 1)$, where $T_s = \int_0^L J_{2s}(x)\,dx = F_2(c_L - c_2(0))$ is total solute pumped out of the ascending limb.

Then the papillary-to-cortical osmolality ratio $r = c_L / c_0$ satisfies

$$r = \frac{c_L}{c_0} = \frac{1}{1 - f_T\,(1 - f_U)}.$$

In particular, $r > 1$ if and only if $f_T > 0$; for fixed $f_U \in [0, 1)$, $r$ is strictly increasing in $f_T$; and for fixed $f_T \in (0, 1)$, $r$ is strictly decreasing in $f_U$.

**Proof sketch.** Integrating the sum $\frac{d}{dx}(F_{1v} + F_{2v} + F_{3v} + F_{4v}) = 0$ over $[0, L]$ and using loop-turn and closed-tip boundary conditions $F_{1v}(L) + F_{2v}(L) = 0$ and $F_{4v}(L) = 0$ gives global volume conservation

$$F_{1v}(0) + F_{3v}(0) + F_{4v}(0) = F_2 + F_{3v}(L),$$

i.e. $F_{\mathrm{net}} = F_2 + F_{3v}(L)$, confirming $F_2 / F_{\mathrm{net}} = 1 - f_U$. Integrating the analogous global solute balance $\frac{d}{dx}(F_{1s} + F_{2s} + F_{3s} + F_{4s}) = 0$ over $[0, L]$ using $c_1(0) = c_3(0) = c_4(0) = c_0$, $F_{1s}(L) + F_{2s}(L) = 0$, $F_{4s}(L) = 0$, and $F_{2s}(0) = -F_2 c_2(0) = -F_2 c_L(1 - f_T)$ yields

$$F_{\mathrm{net}}\,c_0 = F_2 c_L(1 - f_T) + F_{3v}(L)\,c_L.$$

Dividing by $F_{\mathrm{net}} c_L > 0$ gives $c_0 / c_L = (1 - f_U)(1 - f_T) + f_U = 1 - f_T(1 - f_U) \in (0, 1]$. Inverting yields $r = [1 - f_T(1 - f_U)]^{-1}$ and all stated monotonicity claims.

## Depends on

- [Loop of Henle steady-state countercurrent multiplier model](loop-of-henle-countercurrent-multiplier.md)

## Proof depends on

- [Loop of Henle steady-state countercurrent multiplier model](loop-of-henle-countercurrent-multiplier.md)

## Sources

- J. L. Stephenson, "Concentration of urine in a central core model of the renal counterflow system", *Kidney International* 2(2) (1972), 85–94 (whole-medulla balance and concentration ratio $r = [1 - f_T(1 - f_U)]^{-1}$ in the zero-diffusion central-core model), <https://doi.org/10.1038/ki.1972.75>.
- A. T. Layton and A. Edwards, *Mathematical Modeling in Renal Physiology*, Springer (2014), Chapter 4 (Stephenson concentration ratio), <https://doi.org/10.1007/978-3-642-27329-2>.
