# One descending sweep

Update the single row at indices `k + 1, …, 1` in descending order,
each to the sum of the two current entries; index `0` is never touched. Because the sweep runs
downwards, each update reads the two old summands.
