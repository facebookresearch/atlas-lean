# Booker curve for pore pressure during undrained cycling

Hsiao and Lin compare the Booker curve with pore-pressure measurements in
Liugui sand, with or without added fines. They consolidate saturated specimens
with drainage, then close the drains and apply a sinusoidal stress at $1$ Hz
under load control in a triaxial cell. Their measured ratio $R_u$ is the rise
in pore pressure divided by the effective confinement at the start of cycling
($100$ kPa), with both pressures in the same units.

The study uses $R_u=1$ as its criterion for initial liquefaction. Take the
cycle count $N_L$ at the first observation of $R_u=1$ as a positive real
input. Let $N$ be the elapsed cycle count, a real number in $[0,N_L]$ that
can include a fraction of a cycle. For a real shape parameter $\beta>0$,
the empirical curve for the ratio is

$$
\widehat R_u(N;N_L,\beta)=\frac{2}{\pi}\arcsin\!\left(\left(\frac{N}{N_L}\right)^{1/(2\beta)}\right).
$$

The hat denotes a model value, not a measurement. The inverse sine is the
principal one in radians, and a positive power of zero is zero.

## Depends on

- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Hsiao and Lin report that
specimen Sand-01 reached $R_u=0.5$ at cycle $52$ and $R_u=1$ at cycle $92$
(§3.2.1, p. 13, Table 4). For their clean sand they recommend
$0.45\le\beta\le 2$. For mixtures containing $30\%$ plastic fines by mass,
they suggest $20\le\beta\le 250$. At $15\%$ plastic fines,
they found that most early readings lay outside the band between the
$\beta=20$ and $\beta=250$ curves (§3.2.2, pp. 18–19, Figs. 14 and 15a–b).
In a different test series on sand and gravel, Pokhrel and Chiaro use
$R_u\ge 0.95$ to set the reference count for initial liquefaction
(§3.1, p. 1287; §3.2, p. 1289, Eq. (2)).

## Sources

- D.-H. Hsiao and C.-C. Lin, [*Effects of the Properties of Fines on the Pore Water Pressure Generation Characteristics of Sand–Silt–Clay Mixtures during Cyclic Loading*](https://mdpi-res.com/d_attachment/applsci/applsci-13-08126/article_deploy/applsci-13-08126.pdf),
  *Applied Sciences* 13 (2023), 8126, §2.2, p. 5, Eq. (1) and p. 6, Fig. 2
  (curve and attribution to Booker and coauthors); §2.3, pp. 6, 8–9 (material,
  drainage and loading); §3.2.1, pp. 13–14, Table 4 (confinement, criterion
  and cycle counts); §3.2.2, pp. 18–19, Figs. 14–15 (parameter ranges and
  early-cycle comparison). Table 4 illustrates fractional $N$ at intermediate
  ratios (p. 14, specimen M-FC30-03), not at $R_u=1$. Treating the first
  observed endpoint count $N_L$ as a positive real is a convention here.
  The formula uses positive $\beta$ and the cycle interval in Fig. 2, with
  parentheses to make the exponent $1/(2\beta)$ explicit.
- A. Pokhrel and G. Chiaro, [*Pore Water Pressure Generation and Energy Dissipation Characteristics of Sand–Gravel Mixtures Subjected to Cyclic Loading*](https://mdpi-res.com/d_attachment/geotechnics/geotechnics-04-00065/article_deploy/geotechnics-04-00065.pdf),
  *Geotechnics* 4 (2024), §§2.1–2.2, pp. 1284–1286, Table 2; §§3.1–3.2,
  pp. 1287–1289, Eq. (2) and Fig. 4. The remark writes $R_u$ for their
  $r_u$. Their shape parameter $\alpha$ corresponds to $\beta$ here.
