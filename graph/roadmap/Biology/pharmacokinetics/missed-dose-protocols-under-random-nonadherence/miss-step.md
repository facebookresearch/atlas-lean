# Miss Step

The update of the consecutive-miss history from state `k`: a taken dose leads to `-k` when
`k < 0` and to `0` otherwise; a missed dose leads to `k - 1` when `k < 0` and to `-1` otherwise.
On every record with a success at or before every time,
`missHistory ξ (n + 1) = missStep (missHistory ξ n) (ξ (n + 1))`.
