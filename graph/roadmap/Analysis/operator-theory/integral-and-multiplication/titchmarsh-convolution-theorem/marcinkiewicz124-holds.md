# Problem 124 of the Scottish Book in Volterra form, as a statement

For every continuous
function $f : \mathbb{R} \to \mathbb{R}$ with $f(0) \ne 0$ and every function
$y : \mathbb{R} \to \mathbb{R}$ that is Lebesgue integrable on $[0, 1]$, if
$\int_0^x y(t) f(x - t)\,dt = 0$ for every $x \in [0, 1]$, then $y = 0$ almost everywhere on
$[0, 1]$.

The page reads the typescript's upper limit as $x$.

As of 7 December 2026, Problem 124 of the Scottish Book is solved in that form only: the Lean
statement `marcinkiewicz124_holds`, the Volterra form stated above, is proved in this library (Lean
4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only `propext`,
`Classical.choice`, `Quot.sound`, as verified at commit 398e3c3677d0b7ad804cbe247d1529e838b1a9ee).

## Sources

- Józef Marcinkiewicz, Problem 124 of the Scottish Book; typescript PDF p.58, printed p.55.
