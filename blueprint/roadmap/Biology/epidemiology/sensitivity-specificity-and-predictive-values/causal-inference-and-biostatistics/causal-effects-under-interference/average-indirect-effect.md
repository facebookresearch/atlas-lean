# Average Indirect Effect

Average indirect effect
`(1/n) ∑ i, ∑ j ≠ i, E[Y j (w with w i := true) - Y j (w with w i := false)]`: for each unit `i`,
the expectation under the assignment masses `mass` (`designExpectation`) of the change in each
other unit `j`'s outcome when unit `i`'s treatment is set to treated rather than untreated while
the others keep `w`, summed over `j ≠ i`; the sum over `i` is divided by `n`, not by
`n(n - 1)`.
