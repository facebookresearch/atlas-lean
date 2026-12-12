# Exercise: reducing and closing a benchmark run

This exercise reduces a printed differential leveling field book from BM 35 to BM 19, checks its arithmetic, finds the signed misclosure and adjusts the intermediate benchmarks by distance. A second part changes the closing elevation to show how the sign of the misclosure sets the direction of every correction.

The readings are the field-book page printed as Fig. 7-4 of the U.S. Navy *Engineering Aid 2* manual cited below. All readings and elevations are in feet; the sight distances are horizontal distances in feet. The pages used are the [differential leveling run](differential-leveling-run.md), the [field-book arithmetic check](differential-leveling-run.md#field-book-arithmetic-check) and the [length-proportional closure adjustment](length-proportional-closure-adjustment.md).

## Data

The run starts on BM 35 at $H_0=133.163$ ft and closes on BM 19, whose known elevation is $H^\ast=136.442$ ft. Each row is one setup $k$: backsight on the previous point, foresight on the named point.

| $k$ | foresight point | $b_k$ | $f_k$ | $s^B_k$ | $s^F_k$ |
|---|---|---|---|---|---|
| 1 | BM 16 | 6.659 | 4.971 | 220 | 220 |
| 2 | BM 17 | 4.968 | 7.452 | 250 | 250 |
| 3 | BM 18 | 4.508 | 5.857 | 310 | 310 |
| 4 | TP 1 | 1.412 | 1.261 | 100 | 100 |
| 5 | BM 19 | 7.073 | 1.785 | 190 | 190 |

## Tasks

1. Compute $\mathrm{HI}_k$ and $H_k$ for every setup.
2. Check the arithmetic with the column sums, and give the signed misclosure $E$.
3. Compute the cumulative distances $D_k$ and the adjusted elevations $\hat H_k$ by distance, to $0.001$ ft. Confirm that BM 19 closes.
4. Adjust instead by setup count, $c^{\mathrm{eq}}_k=-E\,k/5$, and name the benchmarks whose rounded elevations differ.
5. Suppose instead that the known elevation of BM 19 were $136.472$ ft, with the same readings. Give $E$ and the adjusted elevations by distance. What closing elevation results if the sign of the correction is reversed by mistake?

## Answers

**Task 1.** The field book's own reduction:

| point | $\mathrm{HI}_k$ | $H_k$ |
|---|---|---|
| BM 35 | | 133.163 |
| BM 16 | 139.822 | 134.851 |
| BM 17 | 139.819 | 132.367 |
| BM 18 | 136.875 | 131.018 |
| TP 1 | 132.430 | 131.169 |
| BM 19 | 138.242 | 136.457 |

**Task 2.** $\sum b_k=24.620$ ft and $\sum f_k=21.326$ ft, and $133.163+24.620-21.326=136.457$ ft agrees with the last line, so the arithmetic checks. The misclosure is $E=136.457-136.442=+0.015$ ft: the run closed high.

**Task 3.** The setup lengths are $\ell_k=440,500,620,200,380$ ft, so $D_k=440,940,1560,1760,2140$ ft and $L=2140$ ft. With $c_k=-0.015\,D_k/2140$:

| point | $D_k$ | $c_k$ | $\hat H_k$ |
|---|---|---|---|
| BM 16 | 440 | $-0.00308$ | 134.848 |
| BM 17 | 940 | $-0.00659$ | 132.360 |
| BM 18 | 1560 | $-0.01093$ | 131.007 |
| TP 1 | 1760 | $-0.01234$ | 131.157 |
| BM 19 | 2140 | $-0.01500$ | 136.442 |

The value at BM 16 is the one the manual prints; the others are computed here from its readings. BM 19 closes on its known elevation.

**Task 4.** Setup-count corrections are $-0.003k$ ft, giving $134.848$, $132.361$, $131.009$, $131.157$ and $136.442$ ft. BM 17 and BM 18 differ from task 3, by $0.001$ and $0.002$ ft, because the setup lengths are unequal; BM 16, TP 1 and BM 19 agree to $0.001$ ft.

**Task 5.** Now $E=136.457-136.472=-0.015$ ft: the run closed low, and every correction raises. The corrections are $+0.015\,D_k/2140$, giving $134.854$, $132.374$, $131.029$, $131.181$ and $136.472$ ft. Reversing the sign gives $136.457-0.015=136.442$ ft at BM 19, $0.030$ ft, twice the misclosure, below the known value.

Part 5 is a variant made up for practice: its closing elevation is not the manual's. No answer above corrects the readings themselves: the adjustment cannot find a mistake in them.

## Sources

- U.S. Navy, *Engineering Aid 2*, NAVEDTRA 14071, Nonresident Training Course (January 1994), chapter 7, Fig. 7-4 “Differential-level circuit and notes for differential leveling,” p. 7-5, for the readings, heights of instrument, elevations, sight distances, column sums and the known elevation of BM 19; pp. 7-5–7-6 for the error of closure and the BM 16 adjustment. Online transcription: [Level Computations](https://www.tpub.com/inteng/7b.htm).
- J. Mahun, *Open Access Surveying Library*, Chapter E “Level Network Adjustment” (dated 9 January 2017), [page 3](https://jerrymahun.com/index.php/home/open-access/9-elevations/172-elevations-chap-e-new?start=2), §3b–e, for the equal and proportional distributions compared in task 4 and the sign check of task 5.
