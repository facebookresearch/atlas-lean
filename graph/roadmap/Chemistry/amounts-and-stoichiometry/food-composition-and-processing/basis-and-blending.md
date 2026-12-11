# Report a composition and blend two food lots

“25% moisture” needs a basis. On a wet basis the denominator is the entire food; on a dry basis it is the dry solids. Convert each report to masses before adding lots. This keeps grams of water per gram of solids separate from grams of water per gram of food.

Write $W$ for water mass, $S$ for the mass of everything other than water, and $M=S+W$. Use nonnegative masses in one unit. For $M>0$, the wet-basis water fraction is $w=W/M$ and the solids fraction is $1-w$. For $S>0$, dry-basis moisture is the ratio $X=W/S$, not a fraction of the whole. For these conversions $S>0$ and $0\le w<1$; use fractions, not percentage numbers, in the [wet-to-dry formula](../moisture-content-on-wet-and-dry-bases/dry-basis-of-wet-basis.md) and its [inverse](../moisture-content-on-wet-and-dry-bases/wet-basis-dry-basis-inv.md):

$$
X=\frac{w}{1-w},\qquad w=\frac{X}{1+X}.
$$

For example, 1 kg of water and 4 kg of solids give 20% moisture wet basis and 25% dry basis. At 3 kg of water per kilogram of solids, 300% dry basis means 75% wet basis. With water but no solids the wet-basis value is 100%; a laboratory cannot report grams of water per gram of dry solids for that sample.

## Blend on a mass basis

Take two positive-mass lots with known bulk wet-basis water fractions and no loss, addition or reaction during mixing. The [ideal-mixer component balance](../process-material-balances/ideal-mixer-and-nonselective-splitter.md) adds water to water and solids to solids. For a batch, apply the [finite-window material balance](../process-material-balances/finite-window-work-in-process-balance.md) to each component; for steady streams, count both inlets over the same time interval. With batch masses $M_1,M_2$ (or mass flow rates measured on a common time basis), the bulk water fraction is

$$
w_{\rm mix}=\frac{M_1 w_1+M_2 w_2}{M_1+M_2}.
$$

Try 1 kg of purée at 80% wet-basis moisture and 3 kg at 60%. They contribute 0.8 kg and 1.8 kg of water: the blend is 2.6/4, or 65% water, not the unweighted average of 70%. This is the composition of the whole blend. A particular scoop need not have that composition unless it represents the blend.

## Depends on

- [Wet basis from dry basis](../moisture-content-on-wet-and-dry-bases/wet-basis-dry-basis-inv.md)
- [Dry basis from wet basis](../moisture-content-on-wet-and-dry-bases/dry-basis-of-wet-basis.md)
- [Ideal mixer and nonselective splitter](../process-material-balances/ideal-mixer-and-nonselective-splitter.md)
- [Finite-window material balance](../process-material-balances/finite-window-work-in-process-balance.md)

## Proof depends on

- [Wet basis from dry basis](../moisture-content-on-wet-and-dry-bases/wet-basis-dry-basis-inv.md)
- [Dry basis from wet basis](../moisture-content-on-wet-and-dry-bases/dry-basis-of-wet-basis.md)
- [Ideal mixer and nonselective splitter](../process-material-balances/ideal-mixer-and-nonselective-splitter.md)
- [Finite-window material balance](../process-material-balances/finite-window-work-in-process-balance.md)

## Sources

- FAO, [Grain Storage Techniques: Drying Principles and General Considerations](https://www.fao.org/4/t1838e/t1838e0u.htm), chapter 5, “Physical Properties of Grain: Moisture Content,” Table 5.2 (the two denominators and their conversion).
- D. Seth, [Introduction to Material and Energy Balance](https://ebooks.inflibnet.ac.in/ftp02/chapter/introduction-to-material-and-energy-balance/), §§3.5.1–3.5.2 (overall and component balances; fraction versus component ratio), §3.6 (batch quantities versus flows), and §3.7, Problem 3 (component balance at a mixing point).
