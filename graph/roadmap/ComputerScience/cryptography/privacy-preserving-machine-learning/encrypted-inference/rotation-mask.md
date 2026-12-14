# Rotation Mask

The zero-one output mask for a rotation by `i < D` keeps exactly the slots whose
coordinate is at least `i`. It selects the part which did not wrap around.
