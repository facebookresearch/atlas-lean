# Solving Burgers by the Cole–Hopf method

Let `K` be a field of characteristic zero, let `x ≠
t`, and let `ν ≠ 0`. For every formal power series `v`, applying Cole–Hopf to the heat construction
with initial profile `initialHeatProfile ν x v` gives the canonical Burgers series: `coleHopf ν x
(heatSolution ν t x (initialHeatProfile ν x v)) = Causal.solution t (burgersRhs ν x) v`.
