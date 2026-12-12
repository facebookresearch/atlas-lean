# Butlast interleave

To drop the last element of `List.interleave xs ys`, interleave
   `xs.dropLast` with `ys` if `ys.length < xs.length`; otherwise
   interleave `xs` with `ys.dropLast`.
