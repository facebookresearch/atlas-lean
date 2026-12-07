# Total Flow Time

Total flow time of a schedule: the sum over all jobs of
`completionTime jobs sched j - (jobs j).release`.

Flow time is completion minus release (Nat subtraction). Total flow satisfies
`∑ (C_j - r_j) = ∑ C_j - ∑ r_j` when every `r_j ≤ C_j`, in particular on valid
schedules completing every job, so minimizing either is equivalent there. With
Nat subtraction it can fail otherwise (a job that never completes contributes
`0 - r_j = 0`). Noncomputable, inheriting the classical case split in
`completionTime`.
