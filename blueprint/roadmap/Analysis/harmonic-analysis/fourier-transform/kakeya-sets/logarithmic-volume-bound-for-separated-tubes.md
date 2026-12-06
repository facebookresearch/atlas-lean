# Logarithmic lower bound for the union of separated unit tubes

The statement that for each natural $n\ge2$ there is a real $c>0$ with the following property for every natural $m$, every real $0<\delta\le1$, and any unit vectors $v_i$ and centers $x_i$ in $\mathbb R^n$ indexed by $i\in\{0,\ldots,m-1\}$: if $|v_i-v_j|\ge\delta$ for distinct indices and $T_i=\bigcup_{-1/2\le t\le1/2}B(x_i+tv_i,\delta)$, with **open** balls, then

$$
\operatorname{vol}\left(\bigcup_i T_i\right)\ge
\frac{c m\delta^{n-1}}{(1+\log(1/\delta))^{2n(2n+5)}}.
$$

Volume is the real conversion of Lebesgue measure, finite here. The distance of directions is their Euclidean distance as unit vectors, not distance between unoriented lines. The centers are unrestricted, and no lower bound on $m$ is assumed.

## Remarks

The unrefereed OpenAI manuscript "Local smoothing for the Euclidean wave equation" (25 October 2026) states a logarithmic bound for tubes in another form, for the Kakeya maximal operator (Corollary 9.1), and claims the Kakeya maximal conjecture (Section 1.1); see [the page of that conjecture](kakeya-maximal-every-positive-loss.md).

## Depends on

The open radius-$\delta$ neighborhood of a closed unit core segment, finite indexed unions, and Euclidean direction separation.

## Proof depends on

- [Critical logarithmic local smoothing](../restriction-and-smoothing/endpoint-wave-estimates/critical-frequency-local-smoothing-logarithmic-loss.md).

Derive the localized logarithmic restriction and tube extension estimate, then transfer to global occupied volume without restrictions on the centers.

## Expansion

Split the logarithmic extension transfer and global localization from the final comparison at half scale. The intermediate union uses twice its auxiliary radius; substitute $\delta/2$ so the final tubes have actual radius $\delta$. Track $2n(2n+5)$ independently of the family size.

## Sources

- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Section 1.1 and Corollary 9.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
