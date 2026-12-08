# Brent's unit-time witness in the weighted schedule model

Let `G` be a Brent DAG of
`n` unit-time jobs and let `m > 0`. With an edge from each listed predecessor to its job,
there is a precedence schedule of duration one per job whose makespan `T` satisfies
`m * T ≤ n + (m - 1) * Brent.span G`. The makespan is the latest finish, or zero for no jobs.
The translation keeps the start steps from `Brent.brent`; it does not require greediness.
