# Average Frobenius error of NMF runs

For a mutation catalogue `A` cast to the reals and, for
each run `r`, signature and exposure matrices $W_r$ and $H_r$, the mean over the runs `r` of the
Frobenius norm $\lVert A - W_r H_r \rVert_F$, the square root of run `r`'s NMF objective (its
squared Frobenius distance); $0$ when there are no runs.
