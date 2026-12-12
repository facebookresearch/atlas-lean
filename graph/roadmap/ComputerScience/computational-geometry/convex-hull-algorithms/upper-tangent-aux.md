# Upper-tangent loop

With no fuel left, return the indices `i` and `j` unchanged and the
count $0$. Otherwise run the rightward walk from `i` and `j` (with fuel `Hr.length + 1`) and then
the leftward walk (with fuel `Hl.length + 1`); stop if neither index moved, and otherwise repeat
from the new indices with one less fuel. Returns the final indices and the total number of
orientation tests. From arbitrary start indices, or with too little fuel, the final indices need
not give an upper tangent; `divideAndConquerUpperHull` states the tangent property only for upper
hull chains of $x$-separated point sets with distinct $x$-coordinates and no three points on a
line, from the start indices and fuel that `upperTangent` uses.
