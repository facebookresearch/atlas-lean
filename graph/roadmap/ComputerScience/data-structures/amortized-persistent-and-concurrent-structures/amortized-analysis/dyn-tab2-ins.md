# Dyn Tab2 Ins

Insert into a table state `(n, l)` with real parameter `c`, with
no hypothesis on `c` in the definition:
`dynTab2Ins c (n, l) = (n + 1, if n < l then l else if l = 0 then 1
else Int.toNat (Int.ceil (c * (l : ℝ))))`. In particular, the empty
table `(0, 0)` goes to `(1, 1)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab2`.)
