# One descending sweep

`sweepDescend N a K` updates the row `a` in place at the indices
`j = K, K - 1, …, 1`, in this order, skipping any `j > N`: each such entry becomes its current value
plus the current entry at index `j - 1`. Index `0` is never touched.
