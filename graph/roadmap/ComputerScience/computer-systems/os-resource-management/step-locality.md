# Step Locality

Step locality: all processor references are relocated, so the trap
mechanism may read physical cell 1 and, on a trap transfer, write cell 0;
otherwise storage outside the accessible section is neither read nor written,
and only the pre-step accessible cells' new values are determined by the
pre-step PSW, visible section, and cell 1.
The definition also determines, from the same data, whether the step memory-traps and, for a step
that does not, the next PSW.
