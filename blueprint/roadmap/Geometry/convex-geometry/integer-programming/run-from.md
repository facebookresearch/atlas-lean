# Run From

Run the search from a given frontier, recording each box selected. Recursion decreases the
sum of the positive weights of the open boxes; no bound or fairness assumption is needed on the
policy. Use `branchAndBound` to start from a single root with no incumbent.
