# Average Direct Effect

Average direct effect `(1/n) ∑ i, E[Y i (w with w i := true) - Y i (w with w i := false)]`:
for each unit `i`, the expectation under the assignment masses `mass` (`designExpectation`) of
the change in unit `i`'s outcome when its own treatment is set to treated rather than untreated
while the other units keep the assignment `w`; the sum over units is divided by `n`.
