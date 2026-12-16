# History

Observations of one infinite history of a replicated object. Snapshot `t` is taken just before
step `t`. The caller designates which replicas count as correct in this history; this is a run-level
classification, not a momentary availability test. A history records, for each replica, its local
payload at every snapshot, the finite batch of update-occurrence IDs delivered at each step, the
method executions started, each identified by its replica and start step, and an optional completion
step for each. A recorded completion must belong to a started execution and cannot precede its
start; an execution may remain without a completion, and one may complete in the step in which it
starts.
