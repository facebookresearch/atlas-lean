# The constraint phase

From `con` with $X$ holding a raw constraint list $r$, $A$ the
table of the values $a$, and the work stacks of the phase empty, the machine reaches, within
$16(|r| + 1)(|\mathrm{tbl}(a)| + |a| + 1)^2$ steps, `yes` if `conCheck a r` and `no` otherwise.
