# Knowledge from an output observation

For a labelled transition system on command and
memory pairs, the knowledge set for command `c`, initial low memory `low` and observation `obs`
consists of the initial high memories `high` from which a finite run from `(c, low, high)`
emits the list `obs.1`. If `obs.2` is `true` (the marker $\Uparrow$), that run must end at a
configuration with no outgoing labelled transition. If it is `false`, there is no restriction
on the endpoint. The empty list permits the zero-step run. An observation is possible exactly
when its knowledge set is nonempty. The formula also works for nondeterministic systems, with
existential run semantics. See Askarov, Hunt, Sabelfeld and Sands (2008), §2, Definitions 2–3.
