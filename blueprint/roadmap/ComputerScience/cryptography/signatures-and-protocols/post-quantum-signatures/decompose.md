# ML-DSA Decompose, HighBits and LowBits

For nonzero $q$ and positive radix $\alpha$,
let $r^+$ be the least nonnegative representative of $r\in\mathbb{Z}_q$. Take $l$ to be the
centered residue of $r^+$ modulo $\alpha$, in $(-\alpha/2,\alpha/2]$, with positive ties. When
$r^+-l=q-1$ return $(0,l-1)$; otherwise return $((r^+-l)/\alpha,l)$, with exact division.
HighBits is the first projection and LowBits the second. FIPS 204, §7.4, Algorithms 36–38,
uses $\alpha=2\gamma_2$ dividing $q-1$.
