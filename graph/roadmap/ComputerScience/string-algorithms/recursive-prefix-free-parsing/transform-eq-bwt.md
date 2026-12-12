# Transform eq bwt

For any linearly ordered input alphabet, positive widths, and two deterministic whole-window
rules, sorting by recursive parse keys and emitting the real rows' padded predecessors gives
the canonical single-sentinel BWT. Each parsing level forces its all-bottom window to trigger;
its bottom is fresh, distinct from every input letter, including an internal separator or a
rank zero. Both parses and their contexts are materialized. This is an output theorem, not a
bounded-workspace construction or a correspondence for treating internal separators as padding.
