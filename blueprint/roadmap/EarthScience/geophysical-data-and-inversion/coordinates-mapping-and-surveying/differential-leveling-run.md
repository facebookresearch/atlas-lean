# Differential leveling run between benchmarks

A differential leveling run carries an elevation from a benchmark through a chain of level setups. Each setup reads a rod on the previous point (backsight) and on the next point (foresight). The run returns instrument heights, observed point elevations and the signed raw misclosure at the closing benchmark.

Let $n\geq1$. The run visits points $P_0,P_1,\dots,P_n$: $P_0$ is the starting benchmark, $P_n$ the closing benchmark, and $P_1,\dots,P_{n-1}$ are turning points or intermediate benchmarks. Setup $k\in\{1,\dots,n\}$ has its backsight rod on $P_{k-1}$ and its foresight rod on $P_k$, so for $k<n$ the foresight point is the backsight point of setup $k+1$. In a loop, $P_n$ is the same mark as $P_0$. Rod readings and elevations share one length unit; sight distances may use another length unit.

**Definition.** A *differential leveling run* consists of a known starting elevation $H_0\in\mathbb R$ of $P_0$, a known closing elevation $H^\ast\in\mathbb R$ of $P_n$ referred to the same vertical datum (for a loop, $H^\ast=H_0$), and, for each setup $k$, a backsight rod reading $b_k\in\mathbb R$, a foresight rod reading $f_k\in\mathbb R$ and sight distances $s^B_k\geq0$ to the backsight rod and $s^F_k\geq0$ to the foresight rod. Starting from the known $H_0$, its *heights of instrument* $\mathrm{HI}_k$ and *observed elevations* $H_k$ are defined for $k=1,\dots,n$ by

$$
\mathrm{HI}_k=H_{k-1}+b_k,\qquad H_k=\mathrm{HI}_k-f_k .
$$

Its *raw misclosure* is the observed minus the known closing elevation,

$$
E=H_n-H^\ast .
$$

With no setups there is no traverse in this model; a one-setup run is permitted. The sight length of setup $k$ is $\ell_k=s^B_k+s^F_k$, and the length of the run is $L=\sum_{k=1}^{n}\ell_k$.

## Readings, signs and units

A rod reading is the height, on the rod's scale, at which the level line of sight meets the rod held on the point. The setup's height difference is $H_k-H_{k-1}=b_k-f_k$, backsight minus foresight: it is positive when $P_k$ is higher than $P_{k-1}$. The sight distances do not enter $\mathrm{HI}_k$, $H_k$ or $E$; they record how much line was leveled and are used only when the misclosure is distributed.

The misclosure is signed. $E>0$ means the run arrived above the known closing elevation, and $E<0$ means it arrived below it. A tolerance compares $|E|$ with an allowable value, but a correction needs the sign. Some texts write the closure as known minus observed; this page always uses observed minus known.

## Example: the first two setups of a printed field book

The U.S. Navy field-book page cited below runs from BM 35, of elevation $H_0=133.163$ ft. Setup 1 reads $b_1=6.659$ ft on BM 35 and $f_1=4.971$ ft on BM 16, with sight distances of $220$ ft each:

$$
\mathrm{HI}_1=133.163+6.659=139.822\ \text{ft},\qquad H_1=139.822-4.971=134.851\ \text{ft}.
$$

Setup 2 reads $b_2=4.968$ ft on BM 16 and $f_2=7.452$ ft on BM 17, with sight distances of $250$ ft each, so $\mathrm{HI}_2=139.819$ ft and $H_2=132.367$ ft. Here $b_2-f_2=-2.484$ ft: BM 17 is lower than BM 16. Adding the foresight instead of subtracting it would give $147.271$ ft, an error of twice that foresight in the carried elevation if the remaining readings are unchanged. The whole run, with $E=136.457-136.442=+0.015$ ft at BM 19, is worked in the [benchmark-run exercise](benchmark-run-worked-exercise.md).

## Field-book arithmetic check

After $k$ setups the observed elevation is $H_0+\sum_{j=1}^k b_j-\sum_{j=1}^k f_j$. This is the [stock-flow telescoping identity](../../../Economics/national-accounts-money-and-prices/stock-flow-identity/stock-eq-initial-add-flows.md) with elevation as the stock, backsights as additions, foresights as subtractions and other changes zero. It checks the computation, not the field accuracy: biased readings can satisfy it exactly.

## Scope

The model is differential leveling with a level line of sight, read on rods held vertically on stable points. It is not trigonometric leveling, which derives a height difference from a vertical angle and a distance. No correction for collimation, curvature, refraction, rod scale or temperature is applied, and no orthometric or other gravity-based correction. The two known elevations are referred to one vertical datum; the definition converts nothing between datums or height systems. It computes elevations from readings; it does not establish that the readings are free of mistakes.

## Depends on

None.

## Proof depends on

- [Finite stock-flow telescoping identity](../../../Economics/national-accounts-money-and-prices/stock-flow-identity/stock-eq-initial-add-flows.md)

## Sources

- M. C. Schomaker and R. M. Berry, [*Geodetic Leveling*, NOAA Manual NOS NGS 3](https://repository.library.noaa.gov/view/noaa/52332) (National Geodetic Survey, August 1981; reprint June 2001), §3.1.1 “General Procedures,” p. 3-1 and Fig. 3-1, for the setup (backsight rod, foresight rod, instrument between them), the height difference as backsight minus foresight, the foresight point of one setup becoming the backsight point of the next, the setup sighting distance $s=s_B+s_F$, and the conditions of a level line of sight, true rod heights and stable points; §2.5, p. 2-45, steps 2–7, for entering the published elevation of the starting mark, the height of instrument as backsight plus elevation, and the new elevation as height of instrument minus foresight. Its corrections in chapter 5 are outside this page.
- U.S. Navy, *Engineering Aid 2*, NAVEDTRA 14071, Nonresident Training Course (January 1994), chapter 7: “Trigonometric Leveling,” pp. 7-1–7-4, as a distinct method; Fig. 7-4 “Differential-level circuit and notes for differential leveling,” p. 7-5, for the BS, HI, FS, elevation and sight-distance columns and the readings used above; “Adjusting Intermediate Bench Mark Elevations,” pp. 7-5–7-6, for level circuits between fixed elevations or around a loop and the error of closure $136.457-136.442=0.015$ ft. Online transcription: [Level Computations](https://www.tpub.com/inteng/7b.htm).
- J. Mahun, *Open Access Surveying Library*, Chapter E “Level Network Adjustment” (dated 9 January 2017), [page 3](https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new?start=2) and [page 4](https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new?start=3), whose worked examples compute the misclosure as measured minus known ($820.03-820.12=-0.09$ ft; $953.49-953.41=+0.08$ ft). Its [page 1](https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new) prints Equation E-1 in the opposite order; this page follows the worked examples and the Navy manual.
