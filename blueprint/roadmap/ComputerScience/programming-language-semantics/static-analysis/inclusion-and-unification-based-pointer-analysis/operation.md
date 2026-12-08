# Normalized pointer operations

The six normalized pointer operations, over program variables
`Var` and allocation sites `Site`: $\mathrm{alloc}\ x\ i\ p$ is $x = \mathrm{alloc}\ p$ at site `i`,
where the initial content `p` is null (`none`) or an integer constant `n` ($\mathrm{some}\ n$);
$\mathrm{addr}\ x_1\ x_2$ is $x_1 = \&x_2$; $\mathrm{copy}\ x_1\ x_2$ is $x_1 = x_2$;
$\mathrm{load}\ x_1\ x_2$ is $x_1 = {*}x_2$; $\mathrm{store}\ x_1\ x_2$ is ${*}x_1 = x_2$; and
$\mathrm{null}\ x$ is $x = \mathrm{null}$.
