# Length-proportional closure adjustment of a leveling run

Distributing the raw misclosure of a leveling run between known benchmarks in proportion to the distance leveled, with its sign reversed, gives adjusted elevations that keep the known starting elevation and end exactly on the known closing elevation.

**Definition (length-proportional closure adjustment).** Take a [differential leveling run](differential-leveling-run.md) with $n$ setups, readings $b_k,f_k$, sight lengths $\ell_k=s^B_k+s^F_k\geq0$ of total $L=\sum_{k=1}^{n}\ell_k>0$, starting elevation $H_0$, known closing elevation $H^\ast$, observed elevations $H_k$ and raw misclosure $E=H_n-H^\ast$. For $k=0,1,\dots,n$ let

$$
D_k=\sum_{j=1}^{k}\ell_j,\qquad
c_k=-E\,\frac{D_k}{L},\qquad
\hat H_k=H_k+c_k ,
$$

respectively the distance leveled from $P_0$ to $P_k$ (including turning points), the cumulative correction, and the adjusted elevation. The calculation returns the ordered profile $(\hat H_0,\ldots,\hat H_n)$. A zero total length is outside its domain, not an instruction to divide by zero.

## Endpoint and increment checks

**Postconditions.** The returned profile satisfies:

1. $\hat H_0=H_0$ and $\hat H_n=H^\ast$;
2. for $k=1,\dots,n$, the adjusted height increment is $\hat H_k-\hat H_{k-1}=(b_k-f_k)-E\,\ell_k/L$, and the increment corrections $-E\,\ell_k/L$ sum to $-E$;
3. if $E>0$ then every $c_k\leq0$, so no elevation is raised; if $E<0$ then every $c_k\geq0$; if $E=0$ then $\hat H_k=H_k$ for all $k$.

The corrections $c_k$ and the misclosure carry the elevation unit. The ratio $D_k/L$ has no unit, so the sight distances may be in feet, meters or paces.

## Why the checks hold

Since $D_0=0$ and $D_n=L$, $\hat H_0=H_0$ and $\hat H_n=H_n-E=H^\ast$. Splitting off the [last term of the sum](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md) gives $D_k-D_{k-1}=\ell_k$, while $H_k-H_{k-1}=b_k-f_k$ by the definition of the run; subtracting $c_{k-1}$ from $c_k$ gives the increment formula. [Multiplying the finite sum by the constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md) $-E/L$ gives $\sum_{k=1}^{n}(-E\,\ell_k/L)=-(E/L)L=-E$. Finally $D_k\geq0$ and $L>0$, so $c_k$ is $-E$ times a nonnegative number.

## Distance weights versus equal setups

The weights are distances leveled, not numbers of setups, and the distances run through turning points whose elevations are not otherwise reported. Distributing equally over the $n$ new elevations instead, $c^{\mathrm{eq}}_k=-E\,k/n$, also returns $\hat H_n=H^\ast$, and the two rules give the same adjusted elevations when all the setup lengths $\ell_k$ are equal. When they are not, they can differ. In the [benchmark-run exercise](benchmark-run-worked-exercise.md) the setup lengths are $440$, $500$, $620$, $200$ and $380$ ft, and to $0.001$ ft BM 17 adjusts to $132.360$ ft by distance and $132.361$ ft by setup count, BM 18 to $131.007$ ft and $131.009$ ft.

## Signs and edge cases

- *Sign of the correction.* With $E$ observed minus known, the correction is $-E$ times the distance fraction. Using $+E$ instead moves the closing elevation to $H^\ast+2E$, twice the original misclosure away from the known value; computing the adjusted closing elevation is the check against this mistake.
- *Loop.* For a run that closes on its starting benchmark, $H^\ast=H_0$ and $E=H_n-H_0$; the rule is the same.
- *Zero length.* The rule needs $L>0$. An individual setup with $\ell_k=0$ receives no share of the correction.
- *Rounding.* Compute the corrections from unrounded $D_k/L$ and carry at least one decimal place more than the readings before rounding the adjusted elevations.

## What the adjustment does not claim

The rule assumes the misclosure is a random error that accumulated progressively along the line. Mistakes and systematic errors must be removed first: spreading a blunder pushes part of it into every adjusted elevation. The adjusted elevations satisfy the closing condition; they are not shown to be the true elevations, and this page does not identify the rule with a least-squares or minimum-variance estimate. Whether $|E|$ is acceptable is a separate tolerance question. The known elevations $H_0$ and $H^\ast$ are held fixed and must be referred to one vertical datum. A difference between two datums is not a leveling misclosure, and the correction is neither a datum transformation nor an orthometric correction.

## Example

In the U.S. Navy example, the run from BM 35 to BM 19 has $L=2140$ ft and $E=136.457-136.442=+0.015$ ft. BM 16 lies $D_1=440$ ft along the line, so

$$
c_1=-0.015\cdot\frac{440}{2140}\approx-0.00308\ \text{ft},\qquad \hat H_1\approx134.848\ \text{ft}\quad\text{(nearest 0.001 ft)}.
$$

At BM 19, $c_5=-0.015$ ft and $\hat H_5=136.457-0.015=136.442$ ft, the known elevation. The observed closing elevation was high, so the corrected points beyond the start are lower in this example.

## Depends on

- [Differential leveling run between benchmarks](differential-leveling-run.md)

## Proof depends on

- [Differential leveling run between benchmarks](differential-leveling-run.md)
- [Last term of a sum over a range](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md)
- [Multiplying a finite sum by a constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)

## Sources

- U.S. Navy, *Engineering Aid 2*, NAVEDTRA 14071, Nonresident Training Course (January 1994), chapter 7: “Adjusting Intermediate Bench Mark Elevations,” pp. 7-5–7-6, for the correction as error of closure times the distance from the starting to the intermediate benchmark over the distance from the starting to the closing benchmark, the assumption that errors occurred progressively along the line, the rule that corrections are subtracted when the observed closing elevation exceeds the known one, and the BM 16 example ($0.015\times440/2140=0.003$, $134.851-0.003=134.848$); Fig. 7-4, p. 7-5, for the readings and sight distances. Online transcription: [Calculating the Allowable Error](https://www.tpub.com/inteng/7b.htm), which carries the end of the adjustment section.
- J. Mahun, *Open Access Surveying Library*, Chapter E “Level Network Adjustment” (dated 9 January 2017): [page 3](https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new?start=2), §3b–e, for the proportional distribution by cumulative backsight-plus-foresight distance over the total distance as a cumulative correction, the equal distribution over the number of raw elevations, the remark that the two agree when the sight distances between points are equal, the closing-point math check and the doubled error from forgetting to reverse the sign of the misclosure, carrying an extra decimal place, and the requirement that mistakes and systematic errors be removed before adjusting; [page 4](https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new?start=3), §4c, for including the distances through turning points and the cancellation of the distance unit (paces).
