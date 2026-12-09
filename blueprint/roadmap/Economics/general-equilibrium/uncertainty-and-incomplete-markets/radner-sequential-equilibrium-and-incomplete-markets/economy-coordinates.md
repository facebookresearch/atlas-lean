# Endowment and utility-chart coordinates of an economy

For chart centres `w h`, one
per household, the real vector indexed by `.inl (h, s, l)` and `.inr (h, j)`. The endowment
entries are copied unchanged: the entry at `.inl (h, s, l)` is `z.1.val h s l`. For each
household, evaluate the chart selected at its centre on that household's utility parameter:
the entry at `.inr (h, j)` is `chartAt (EuclideanSpace ℝ (Fin d)) (w h) (z.2 h) j`. The
resulting real entries are chart coordinates when the parameter lies in that chart's source;
outside the source they have no coordinate interpretation.
