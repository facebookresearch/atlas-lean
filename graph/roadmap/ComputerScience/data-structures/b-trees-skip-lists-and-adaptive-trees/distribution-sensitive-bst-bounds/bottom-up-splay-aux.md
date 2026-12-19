# Bottom Up Splay Aux

Splay the focused node upward and count single rotations. Two ancestors give a zig-zig
or zig-zag step; a single remaining ancestor gives the final zig at the root. In a zig-zig
step the grandparent-parent edge is rotated first.
