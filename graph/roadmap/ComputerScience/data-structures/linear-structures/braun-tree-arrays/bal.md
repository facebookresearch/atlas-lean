# Bal

`bal n xs` (Chapter 4, §4.3.1): returns the pair `(t, zs)` where
`t` is built from the first `n` elements of `xs` and `zs` is the
remainder. If the left recursive call exhausts the input it returns
`(l, [])` and the second recursive call is skipped. Both recursive
calls decrease `n` (`(n+1)/2 < n+1` and `n - (n+1)/2 < n+1`), so
`omega` discharges both decreasing goals.
