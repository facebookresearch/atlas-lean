# The Fourier-sine operator has real index one

T=sin(t/2)+cos(t/2)d_tilde is a Fredholm map from the even to the odd real fixed Hilbert spaces in either epsilon model, is onto, and has real one-dimensional kernel spanned by e_1+e_(−1)+2e_0. Therefore its real Fredholm index is+1.

## Proof sketch

For the auxiliary complex operator S=2i exp(it/2)T, one computes S e_n=−2e_n for n>0, S e_0=e_1−e_0 and S e_n=2e_(n+1) for n<0. Its kernel is exactly the displayed line. A bounded complex right inverse sends e_n to−e_n/2 for n>0 and to e_(n−1)/2 for n≤0. Multiplication by2i exp(it/2) is invertible, so T has a complex bounded right inverse. T commutes ordinary conjugation, and anticommutes coordinate reflection, exactly intertwining J_even and J_odd in the reflected model. Average a right inverse R_T as(R_T+J_even R_T J_odd)/2 to obtain a bounded real right inverse. The kernel vector is real and even under reflection, so its fixed kernel has real dimension1.

## Depends on

- [The real and reflected-real Fourier-sign Kasparov cycles](../bott-cycle-proofs/real-fourier-sign-cycle.md)

## Proof depends on

- [Complexification preserves a real Hilbert Fredholm operator](../real-complex-comparison/real-hilbert-fredholm-complexification.md)

## Sources

- Bott periodicity, Chapter4 of the Münster Focused Semester KK-theory lecture notes hosted by Siegfried Echterhoff, pp.1–5 — [source edition](https://ivv5hpp.uni-muenster.de/u/echters/Focused-Semester/lecturenotes/BottPeriodicity.pdf), §4.3, pp.3–4, Fourier computation.
- M. F. Atiyah and I. M. Singer, Index theory for skew-adjoint Fredholm operators, Publications Mathématiques de l’IHÉS37 (1969),5–26; published original NUMDAM scan — [source edition](https://www.numdam.org/item/PMIHES_1969__37__5_0.pdf), §1 real Fredholm index, printed pp.5–6.
