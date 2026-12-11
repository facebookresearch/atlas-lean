# Bounded Run

A bounded resampling run. The selector observes only previous assignments and event
labels, its independent rule seed, and the current assignment. The assignment is checked
after the last permitted resampling, including when the budget is zero.
